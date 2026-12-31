"""Independent physical byte-address replay machine for the 37N diamond chain.

Assigns a unique nonzero token to every (producer, logical_index) byte, verifies
contiguous birth, non-overlapping writes, prefix-copy source identity, logical
slice ordering on read, cross-stage handoff at tick 80*j, and residue-column
coverage across all 641 single-stage kernel-exported instances plus 10 shipped
four-stage JSON traces. Runs 10 destructive negative controls.
"""
from array import array
from copy import deepcopy
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
EXAMPLES = ROOT / "examples"

KINDS = ("mixed", "prefix", "whole", "static")
NAMES = tuple(ch + str(i) for i in range(4) for ch in "hapbdefgz") + ("out",)
MODES = {0: range(6784, 6912), 1: range(7488, 7744), 2: range(7488, 7744), 3: range(7744, 7745)}
HALVES = {0: (6784, 6847, 6848, 6911), 1: (7488, 7619, 7743), 2: (7488, 7743), 3: (7744,)}
TEMPLATES = {0: "template_k4_trace.json", 1: "template_k1_trace.json", 2: "template_k1_trace.json", 3: "template_k0_trace.json"}


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def load_json(path):
    return json.loads(Path(path).read_bytes())


def build_chain_dag(expected_graph, n):
    bare = load_json(DATA / "stage1_graph.json")
    nodes = {}
    for j in range(n):
        for name, op in bare["nodes"].items():
            prev = "x" if j == 0 else f"s{j - 1}_out"
            deps = [prev if k == "x" else f"s{j}_{k}" for k in op["deps"]]
            nodes[f"s{j}_{name}"] = dict(op, deps=deps)
    expect = {"nodes": nodes, "inputs": bare["inputs"], "outputs": [f"s{n - 1}_out"]}
    need(expected_graph is None or expected_graph == expect, "DAG mismatch")
    return expect


def make_symbols(g):
    widths = {"x": 64, **{name: op["bytes"] for name, op in g["nodes"].items()}}
    return {k: array("I", range(i * 8192, i * 8192 + w)) for i, (k, w) in enumerate(widths.items(), 1)}


def replay(g, values, trace, n, ordered=False):
    cap = trace["capacity"]
    need(type(cap) is int and 64 <= cap <= 7744, "capacity")
    blank = array("I", [0]) * cap
    ram = blank[:]
    ram[0:64] = values["x"]
    nodes = g["nodes"]
    extent = {"x": (0, 64)}
    done = set()
    tick = -1
    top = peak = live = 64
    count = pay = links = multi = reads = 0

    def reserve(addr, data):
        nonlocal top, peak, live
        end = addr + len(data)
        need(type(addr) is int and 64 <= addr < end <= cap, "out of bounds")
        need(ram[addr:end] == blank[:len(data)], "write to live byte")
        ram[addr:end] = data
        top = max(top, end)
        live += len(data)
        peak = max(peak, live)

    def release(start, width):
        nonlocal live
        ram[start:start + width] = blank[:width]
        live -= width

    for step in trace["steps"]:
        now = step["t"]
        need(type(now) is int and now > tick, "clock order")
        tick = now
        if "run" in step:
            k = step["run"]
            need(set(step) == {"run", "t", "at", "read"} and k in nodes and k not in done, "run")
            need(set(step["read"]) == set(nodes[k]["deps"]), "input set")
            for parent, slices in step["read"].items():
                need(parent in extent, "read after release")
                need(1 <= len(slices) <= 2, "read descriptors")
                if len(slices) > 1:
                    need(not ordered, "scatter read forbidden")
                    multi += 1
                data = array("I")
                for base, size in slices:
                    need(type(base) is type(size) is int and 0 <= base < base + size <= cap, "read bounds")
                    data.extend(ram[base:base + size])
                need(data == values[parent], "logical byte order")
                reads += 1
            reserve(step["at"], values[k])
            extent[k] = (step["at"], len(values[k]))
            done.add(k)
            if k.endswith("_h0") and k != "s0_h0":
                links += 1
                pred = f"s{links - 1}_out"
                need(
                    tick == 80 * links and set(extent) == {"x", pred, k} and extent[pred][0] + 64 <= extent[k][0],
                    "cross-stage port",
                )
        elif "move" in step:
            k = step["move"]
            need(set(step) == {"move", "t", "src", "size", "dst"} and k in extent and k != "x", "move")
            addr, width = extent[k]
            x, w, y = step["src"], step["size"], step["dst"]
            need(type(w) is type(x) is int and 0 < w <= width and x == addr, "invalid prefix")
            need(ram[x:x + width] == values[k], "source identity")
            reserve(y, ram[x:x + w])
            need(y == x + width, "not a prefix rotation")
            release(x, w)
            extent[k] = (x + w, width)
            count += 1
            pay += w
        else:
            k = step["free"]
            need(set(step) == {"t", "free"} and k in extent and k != "x", "release")
            release(*extent.pop(k))
    need(done == set(nodes) and set(extent) == {"x", *g["outputs"]} and links == n - 1, "only final result")
    out = g["outputs"][0]
    start, width = extent[out]
    need(live == 128 and ram[:64] == values["x"] and ram[start:start + width] == values[out], "final values")
    need(count == trace["copies"] and pay == trace["payload"], "false charge")
    return {
        "copies": count,
        "payload": pay,
        "runs": len(done),
        "reads": reads,
        "gathers": multi,
        "handoffs": links,
        "peak_live": peak,
        "right_edge": top,
    }


def expand_actions(case, g, n):
    mode, cap, rows, log = case
    need(len(rows) == 37 and sorted(r[0] for r in rows) == list(range(37)), "row domain")
    data = {NAMES[key]: (b, e, c, w, x, y) for key, b, e, c, w, x, y in rows}
    need(all(type(x) is int and x >= 0 for r in rows + log for x in r), "integer stream")
    need(sorted(log) == sorted([i, c, x, y - x, x + w] for i, b, e, c, w, x, y in rows if c < e), "command binding")
    old = load_json(DATA / TEMPLATES[mode])["steps"]
    origin = []
    for i, b, e, c, w, x, y in rows:
        name = NAMES[i]
        need(w == g["nodes"]["s0_" + name]["bytes"] and x <= y <= x + w and y + w <= cap - 64, "window")
        need(b <= c <= e and (c < e) == (x < y), "copy clock")
        origin.append((b, "run", name))
        if c < e:
            origin.append((c, "copy", name))
        if name != "out":
            origin.append((e, "free", name))
        else:
            need(c == 81, "handoff release")
    expected = [(t + int(t > 0), k, v) for t, s in enumerate(old) for k, v in s.items() if k != "at"]
    need(sorted(origin) == expected, "frozen template times")
    need(all(NAMES[i].startswith("b") for i, *_ in log), "copy name")
    seen = [set() for _ in range(4)]
    for i, _, x, w, _ in log:
        s = i // 9
        seen[s].update(a % ((24 - s) * 64) for a in range(x, x + w))
    for s, u in enumerate((1536, 1472, 1408, 1344)):
        short = set(range(max(0, cap - 64 - 4 * u), u))
        need(seen[s] >= short, "unpaid short column")
        if mode == 1:
            need(seen[s] == short, "nonsharp column payment")
    steps = []
    for j in range(n):
        clock = 80 * j
        for name, (b, e, c, w, x, y) in data.items():
            key = f"s{j}_{name}"
            reads = {}
            for pred in g["nodes"][key]["deps"]:
                if pred == "x":
                    reads[pred] = [[0, 64]]
                    continue
                stage, parent = pred.split("_")
                pb, pe, pc, pw, px, py = data[parent]
                at = clock + b - 80 * int(stage[1:])
                need(pb < at <= pe, "edge lifetime")
                if at <= pc:
                    reads[pred] = [[64 + px, pw]]
                else:
                    parts = [[64 + px + pw, py - px], [64 + py, px + pw - py]]
                    reads[pred] = [part for part in parts if part[1]]
            steps.append({"t": clock + b, "run": key, "at": 64 + x, "read": reads})
            if key != g["outputs"][0]:
                steps.append({"t": clock + e, "free": key})
        for i, c, x, w, dst in log:
            steps.append({"t": clock + c, "move": f"s{j}_{NAMES[i]}", "src": x + 64, "dst": dst + 64, "size": w})
    steps.sort(key=lambda s: s["t"])
    costs = (2304 - 3 * (cap - 6784), 7744 - cap, 1536, 0)
    return {
        "capacity": cap,
        "mode": KINDS[mode],
        "steps": steps,
        "copies": n * (4, 1, 1, 0)[mode],
        "payload": n * costs[mode],
    }


def controls():
    g = load_json(EXAMPLES / "graph.json")
    values = make_symbols(g)
    trace = load_json(EXAMPLES / "prefix_7743.json")
    bad = {}

    def reject(tag, w, reason, ordered=False):
        try:
            replay(g, values, w, 4, ordered)
        except ValueError as e:
            need(str(e) == reason, f"wrong rejection {tag}: {e}")
            bad[tag] = reason
        else:
            raise ValueError("mutation survived: " + tag)

    def damage(op, key):
        w = deepcopy(trace)
        return w, next(s for s in w["steps"] if s.get(op) == key)

    w, m = damage("move", "s0_b0"); m["dst"] -= 1
    reject("byte_machine: release_before_write", w, "write to live byte")
    w, m = damage("move", "s0_b0"); m["size"] = 0
    reject("byte_machine: zero_length", w, "invalid prefix")
    w, m = damage("run", "s0_p0"); m["at"] += 1
    reject("byte_machine: one_byte_over_capacity", w, "out of bounds")
    w, m = damage("run", "s0_e0"); m["read"]["s0_b0"].reverse()
    reject("byte_machine: reverse_slices", w, "logical byte order")
    w, m = damage("run", "s0_e0"); m["read"]["s0_b0"] = [[3136, 1536]]
    reject("byte_machine: single_base_for_rotated_view", w, "logical byte order")
    w, m = damage("run", "s1_h0"); m["read"] = {}
    reject("byte_machine: missing_predecessor", w, "input set")
    w, m = damage("free", "s0_out"); m["t"] = 79; w["steps"].sort(key=lambda s: s["t"])
    reject("byte_machine: early_handoff_release", w, "read after release")
    w, m = damage("free", "s0_out"); m["t"] = 80
    reject("byte_machine: shared_clock", w, "clock order")
    reject("byte_machine: undercount", dict(trace, payload=3), "false charge")
    reject("byte_machine: ordered_consumer", trace, "scatter read forbidden", True)
    return bad


def audit_stream(stream_path):
    g1 = build_chain_dag(None, 1)
    g4 = build_chain_dag(load_json(EXAMPLES / "graph.json"), 4)
    val1 = make_symbols(g1)
    val4 = make_symbols(g4)
    seen = set()
    samples = []
    for line in Path(stream_path).read_text().splitlines():
        case = json.loads(line)
        kind, cap = case[:2]
        need(type(kind) is type(cap) is int and kind in MODES and cap in MODES[kind] and (kind, cap) not in seen, "export key")
        seen.add((kind, cap))
        w = expand_actions(case, g1, 1)
        a = replay(g1, val1, w, 1, kind >= 2)
        need(a["gathers"] == (8, 2, 0, 0)[kind] and a["peak_live"] == 6208, "read count or peak")
        if cap in HALVES[kind]:
            ref = load_json(EXAMPLES / f"{KINDS[kind]}_{cap}.json")
            need(expand_actions(case, g4, 4) == ref, "cold stream vs JSON")
            report = replay(g4, val4, ref, 4, kind >= 2)
            samples.append({"mode": KINDS[kind], "capacity": cap, **report})
    need(seen == {(k, b) for k in MODES for b in MODES[k]} and len(samples) == 10, "coverage")
    return {"single_stage": len(seen), "mixed": 128, "prefix": 256, "whole": 256, "static": 1, "examples": samples}
