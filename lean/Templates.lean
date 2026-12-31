import Checks

namespace Scatter
open Diamond Diamond.Node Diamond.Stage

-- Near five slots the last 256 bytes of slack can be filled one byte
-- at a time. Only P0 and the initial address of B0 have to slide; E0
-- begins at the left boundary. The other three cores never move.
def high : Layout := fun r =>
  match r.n with
  | core s0 .P => still (rising 4352)
  | core s0 .B => ⟨rising 2816,fixed 3072⟩
  | core s0 .E => still (fixed 0)
  | _ => still (fixed (r.src*64))

-- In the two mixed bands use four short prefix transfers. Hold the
-- fourth subarena fixed; the other three absorb spare bytes at the top.
private def boundary : Stage → Nat
  | s0 => 6720 | s1 => 6656 | s2 => 6592 | s3 => 6528

private def edge (j : Stage) (w : Nat) : Line :=
  ⟨boundary j-w,decide (j ≠ s3)⟩

def mixed : Layout := fun r =>
  match r.n with
  | core j .H => still (edge j (3*stride j))
  | core j .A | core j .G => still (edge j (4*stride j))
  | core j .P => still (edge j (2*stride j))
  | core j .B => ⟨edge j (3*stride j),fixed (2*stride j)⟩
  | core j .D | core j .F => still (edge j (stride j))
  | core _ .E => still (fixed 0)
  | tip j => still (edge j 64)
  | out => still (fixed 64)

abbrev highRows := plan116.map River.prepare
abbrev mixedRows := plan96.map River.prepare

theorem checkedHigh : Scatter.accepted (rising 7424) high highRows = true := by decide +kernel
theorem checkedMixed : Scatter.accepted (rising 6720) mixed mixedRows = true := by decide +kernel

private theorem timing {rs : List Row} {c m t : Nat} (ready : River.Ready rs)
    (good : Diamond.accepted rs c m t = true) (ok : c ≤ 120) : River.Good 7744 rs := by
  simp only [Diamond.accepted,Bool.and_eq_true] at good
  exact ⟨ready,c,good.1.1,ok⟩

def upper (B : Nat) (lo : 7488 ≤ B) (hi : B < 7744) : Scene B where
  rows := highRows
  plan := high
  cap := rising 7424
  d := B-7488
  hd := by omega
  enough := by simp [Line.val,rising]; omega
  timing := timing River.ready116 River.pass116 (by decide)
  tested := checkedHigh

def middle (B : Nat) (band : River.Band B) : Scene B where
  rows := mixedRows
  plan := mixed
  cap := rising 6720
  d := B-6784
  hd := by unfold River.Band at band; omega
  enough := by unfold River.Band at band; simp [Line.val,rising]; omega
  timing := timing River.ready96 River.pass96 (by decide)
  tested := checkedMixed

def movers (rs : List Row) := rs.filter (fun r => decide (r.cut < r.last))
def Scene.log {B : Nat} (s : Scene B) (j : Nat) :=
  (movers s.rows).map (fun r => command s.plan r s.d j)

-- Reduce the finite lists first, before introducing symbolic capacities.
theorem highNames : (movers highRows).map Row.n = [core s0 .B] := by decide +kernel
theorem mixedNames : (movers mixedRows).map Row.n =
    [core s0 .B,core s1 .B,core s2 .B,core s3 .B] := by decide +kernel

private def sizes (s : Scene B) := (movers s.rows).map s.plan
private def bill (sh : List Shift) (d : Nat) := (sh.map fun p => p.next.val d-p.src.val d).sum
private theorem meter (s : Scene B) (j : Nat) :
    (s.log j).length = (sizes s).length ∧ volume (s.log j) = bill (sizes s) s.d := by
  simp only [Scene.log,sizes,List.length_map,volume,bill,List.map_map]
  exact ⟨True.intro,rfl⟩

private def hiShape : List Shift := [⟨rising 2816,fixed 3072⟩]
private def midShape : List Shift := [⟨rising 2112,fixed 3072⟩,⟨rising 2240,fixed 2944⟩,
    ⟨rising 2368,fixed 2816⟩,⟨fixed 2496,fixed 2688⟩]
private theorem highLog : (movers highRows).map high = hiShape := by rfl
private theorem mixedLog : (movers mixedRows).map mixed = midShape := by rfl

private theorem highPrice (d : Nat) : bill hiShape d = 256-d := by
  simp [bill,hiShape,fixed,rising,Line.val]
  omega
private theorem midPrice (d : Nat) (h : d < 128) : bill midShape d = 2304-3*d := by
  simp [bill,midShape,fixed,rising,Line.val]
  omega

theorem priceHigh (B : Nat) (lo : 7488 ≤ B) (hi : B < 7744) (j : Nat) :
    ((upper B lo hi).log j).length = 1 ∧ volume ((upper B lo hi).log j) = 7744-B := by
  obtain ⟨n,t⟩ := meter (upper B lo hi) j
  have eq : sizes (upper B lo hi) = hiShape := highLog
  rw [eq] at n t
  rw [highPrice] at t
  refine ⟨n, t.trans ?_⟩
  change 256-(B-7488) = 7744-B
  omega

theorem priceMixed (B : Nat) (b : River.Band B) (j : Nat) :
    ((middle B b).log j).length = 4 ∧ volume ((middle B b).log j) = 2304-3*(B-6784) := by
  obtain ⟨n,t⟩ := meter (middle B b) j
  have eq : sizes (middle B b) = midShape := mixedLog
  rw [eq] at n t
  exact ⟨n,t.trans (midPrice (B-6784) (by unfold River.Band at b; omega))⟩

end Scatter
#print axioms Scatter.checkedHigh
#print axioms Scatter.checkedMixed
#print axioms Scatter.highNames
#print axioms Scatter.mixedNames
#print axioms Scatter.priceHigh
#print axioms Scatter.priceMixed
