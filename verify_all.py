"""Cold single-entry verifier for the 37N SRAM rematerialization separation suite.

Uses Python 3 standard library only, compiles all 39 pure-Init Lean 4.36.0 modules
inside a temporary directory, replays every module with leanchecker -v, checks all
201 public #print axioms reports, exports 641 single-stage instances via Emit.lean,
replays them plus 10 four-stage traces through python/byte_machine.py, and executes
13 destructive negative controls (10 physical + 3 Lean kernel mutations).
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEANDIR = ROOT / "lean"
PYDIR = ROOT / "python"
sys.path.insert(0, str(PYDIR))

import byte_machine

MAX_FILE_BYTES = 2 * 1024 * 1024
DISALLOWED_SUFFIXES = {".bin", ".olean", ".o", ".pyc", ".so", ".a", ".exe", ".pdf"}
DISALLOWED_DIRS = {"__pycache__", ".lake", ".git"}
ASCII_SUFFIXES = {".py", ".json", ".toml", ".sh", ".md", ".tex"}
ASCII_NAMES = {"LICENSE", "lean-toolchain"}

EMAIL_RE = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")
ABS_PATH_RE = re.compile(r"(?:" + "file" + ":///|/" + "home" + "/|/" + "Users" + "/)")
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}"
    r"|192\.168\.\d{1,3}\.\d{1,3}"
    r"|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}"
    r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}"
    r"|127\.\d{1,3}\.\d{1,3}\.\d{1,3})\b"
)

GAP = ("Gap", "Gap.Unbounded", "Gap.Batch", "Gap.Network", "Gap.Cut")
DIAMOND = (
    "Diamond", "Projection", "Accounting", "Carry", "Walls", "Frontier",
    "Plan", "Tables", "Serial", "Exact", "Absolute", "Canary",
)
RIVER = ("River", "Ports", "Tiles", "Stitch", "Compose", "Scaling", "Skyline", "Switch")
NEW = (
    "Scatter", "Residue", "Obstruction", "Affine", "Rotate", "Checks",
    "Templates", "Wire", "Supply", "Threshold", "Capacity", "Readback",
    "Separation", "Emit",
)
ORDER = GAP + DIAMOND + RIVER + NEW
HEADLINE_SCATTER = (
    "untouched", "columnRun", "mustTouch", "columnDebt", "perStage", "lower",
    "bothViews", "copySpace", "motion", "Scene.transient", "Scene.occupied",
    "checkedHigh", "checkedMixed", "priceHigh", "priceMixed", "execute",
    "rigidSupply", "free", "fourSupply", "splitExact", "pureExact", "wholeExact",
    "threeWay", "oneByteEach", "packThree", "packFour", "pinnedRead", "readCharge",
    "checkedOrdered", "noIdleGain", "readGap", "silent", "mixedBreak", "mixedSeparation",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|opaque|partial|extern|implemented_by|run_tac|run_cmd|macro|elab|Mathlib)\b"
)


def need(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check_hygiene():
    files = 0
    max_sz = 0
    for p in sorted(ROOT.rglob("*")):
        if any(part in DISALLOWED_DIRS for part in p.relative_to(ROOT).parts):
            raise RuntimeError(f"disallowed directory entry: {p.relative_to(ROOT)}")
        if not p.is_file():
            continue
        files += 1
        rel = p.relative_to(ROOT)
        lname = p.name.lower()
        need(p.suffix.lower() not in DISALLOWED_SUFFIXES, f"disallowed suffix: {rel}")
        need(lname != "status.md" and not lname.startswith("readme_for_"), f"handover file: {rel}")
        raw = p.read_bytes()
        max_sz = max(max_sz, len(raw))
        need(len(raw) <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({len(raw)})")
        txt = raw.decode("utf-8")
        if p.suffix.lower() in ASCII_SUFFIXES or p.name in ASCII_NAMES:
            for idx, ch in enumerate(txt):
                need(ord(ch) < 128, f"non-ASCII char in {rel} at offset {idx}: {ch!r}")
        need(EMAIL_RE.search(txt) is None, f"email pattern in {rel}")
        need(ABS_PATH_RE.search(txt) is None, f"absolute local path pattern in {rel}")
        need(PRIVATE_IP_RE.search(txt) is None, f"private IP pattern in {rel}")
    return {"files_checked": files, "max_bytes": max_sz}


def check_lean_and_emit():
    sources = {}
    public = []
    theorems_total = 0
    set_option_count = 0
    for i, mod in enumerate(ORDER):
        rel = mod.replace(".", "/") + ".lean"
        src = (LEANDIR / rel).read_text()
        code_only = re.sub(r"/-.*?-/", " ", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", " ", code_only)
        need(FORBIDDEN_LEAN_RE.search(code_only) is None, f"forbidden token in {rel}")
        set_option_count += len(re.findall(r"\bset_option\b", code_only))
        dep = "Init" if i == 0 else "Absolute" if mod == "River" else ORDER[i - 1]
        imps = re.findall(r"^import\s+(.*)$", src, re.M)
        need(imps == [dep], f"import mismatch in {rel}: {imps} != {[dep]}")
        theorems_total += len(re.findall(r"^\s*(?:private\s+)?theorem\s+[A-Za-z0-9_.']+", src, re.M))
        bindings = re.findall(r"^#print\s+axioms\s+([.\w]+)$", src, re.M)
        if mod in NEW:
            shown = sorted(x.split(".")[-1] for x in bindings)
            declared = sorted(re.findall(r"^theorem\s+(\w+)", src, re.M))
            need(shown == declared, f"public declaration mismatch in {mod}")
            need(all(x.startswith("Scatter.") for x in bindings), f"foreign declaration in {mod}")
        public.extend(bindings)
        sources[mod] = src

    need(set_option_count == 0, f"expected 0 set_option directives, found {set_option_count}")
    need(theorems_total == 290, f"expected 290 theorems, got {theorems_total}")
    need(len(public) == len(set(public)) == 201, f"expected 201 unique #print axioms, got {len(public)}")
    need(all("Scatter." + name in public for name in HEADLINE_SCATTER), "missing headline Scatter theorem")

    with tempfile.TemporaryDirectory() as td:
        wdir = Path(td) / "work"
        shutil.copytree(LEANDIR, wdir)
        env = dict(os.environ, LEAN_PATH=str(wdir), LEAN_SRC_PATH=str(wdir))
        env.pop("LEAN_NUM_THREADS", None)
        env["MIMALLOC_ARENA_RESERVE"] = "16384"

        def run_cmd(args, negative=False):
            cp = subprocess.run(
                args,
                cwd=wdir,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=300,
            )
            if negative:
                need(
                    cp.returncode == 1
                    and "error:" in cp.stdout
                    and re.search(
                        r"out of memory|maximum number|timeout|unknown module|unknown identifier|unknown constant|stack overflow|recursion depth",
                        cp.stdout,
                        re.I,
                    )
                    is None,
                    f"wrong Lean neg rejection for {args}: rc={cp.returncode} msg={cp.stdout[:350]}",
                )
                return cp.stdout
            need(
                cp.returncode == 0 and re.search(r"(?:error|warning):", cp.stdout) is None,
                f"Lean failed {args}: rc={cp.returncode} msg={cp.stdout[:600]}",
            )
            return cp.stdout

        ver = run_cmd(["lean", "--version"])
        need("version 4.36.0," in ver, f"unexpected Lean version: {ver}")

        transcript_parts = []
        for mod in ORDER:
            rel = mod.replace(".", "/")
            out = run_cmd(["lean", "-j1", "-s16384", "-M1024", "-o", f"{rel}.olean", f"{rel}.lean"])
            transcript_parts.append(out)
        replayed = []
        for mod in ORDER:
            rep = run_cmd(["leanchecker", "-v", mod])
            need(rep.splitlines().count("replaying " + mod) == 1, f"leanchecker mismatch on {mod}: {rep}")
            replayed.append(mod)

        transcript = "\n".join(transcript_parts)
        ax = re.findall(r"'([.\w]+)' depends on axioms: \[([^\]]+)\]", transcript)
        ax.extend((x, "") for x in re.findall(r"'([.\w]+)' does not depend on any axioms", transcript))
        proved = dict(ax)
        need(len(ax) == 201 and set(proved) == set(public), f"axiom coverage mismatch: {len(ax)}")
        need(
            all(not a or set(a.split(", ")) <= ALLOWED_AXIOMS for a in proved.values()),
            "nonstandard axioms detected",
        )

        # Export 641 single-stage instances via Emit.lean (no proof module imports Emit)
        emitted = run_cmd(["lean", "-j1", "-s16384", "-M1024", "--run", "Emit.lean"])
        inst_path = wdir / "instances.jsonl"
        inst_path.write_text(emitted)

        # Physical byte-machine audit while instances.jsonl exists
        bm_neg = byte_machine.controls()
        bm_res = byte_machine.audit_stream(inst_path)

        # 3 destructive Lean kernel negative controls
        neg_specs = [
            ("Threshold", "Remat N B \u2194 7744 \u2264 B", "Remat N B \u2194 7743 \u2264 B", "lean: pure_threshold_7743"),
            ("Separation", "N*(7744-B) \u2264 T \u2227 T < 1536*N", "N*(7744-B) \u2264 T \u2227 T < 1535*N", "lean: read_gap_1535"),
            ("Separation", "offer N B + 2304*N \u2264 t", "offer N B + 2305*N \u2264 t", "lean: mixed_break_2305"),
        ]
        lean_negs = []
        for mod, old, new, tag in neg_specs:
            src = sources[mod]
            need(src.count(old) == 1, f"mutation target mismatch for {tag}")
            fn = f"Neg_{tag.split(': ')[1]}.lean"
            (wdir / fn).write_text(src.replace(old, new, 1))
            run_cmd(["lean", "-j1", "-s16384", "-M1024", fn], negative=True)
            lean_negs.append(tag)

    return {
        "toolchain": "v4.36.0",
        "pure_init": True,
        "modules": len(ORDER),
        "theorems": theorems_total,
        "public_axioms": len(proved),
        "set_options": set_option_count,
        "leanchecker_replayed": len(replayed),
        "axioms_subset_of": sorted(ALLOWED_AXIOMS),
    }, bm_res, list(bm_neg.keys()), lean_negs


def main():
    hyg = check_hygiene()
    lean, bm, bm_negs, lean_negs = check_lean_and_emit()
    all_neg = bm_negs + lean_negs
    summary = {
        "all_passed": True,
        "hygiene": hyg,
        "lean": lean,
        "physical": bm,
        "negative_controls_passed": len(all_neg),
        "negative_controls": all_neg,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
