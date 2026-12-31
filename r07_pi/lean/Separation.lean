import Readback

namespace Scatter
open Diamond Diamond.Node Diamond.Stage

private def orderedLayout : Layout := fun r => ⟨fixed (64*r.src),fixed (64*r.dst)⟩

theorem checkedOrdered : accepted (fixed 7424) orderedLayout highRows = true := by decide +kernel

def blockPlan (B : Nat) (lo : 7488 ≤ B) : Scene B where
  rows := highRows
  plan := orderedLayout
  cap := fixed 7424
  d := 0
  hd := by decide
  enough := by change 7424 ≤ B-64; omega
  timing := (upper 7488 (by decide) (by decide)).timing
  tested := checkedOrdered

private theorem uncut (B : Nat) (lo : 7488 ≤ B) : Atomic (blockPlan B lo) := by
  have all : highRows.all (fun r => decide (right orderedLayout r 0 = left orderedLayout r 0 ∨
      right orderedLayout r 0 = left orderedLayout r 0+len r)) = true := by decide +kernel
  intro r m
  exact of_decide_eq_true (List.all_eq_true.mp all r m)

private theorem blockPrice (B : Nat) (lo : 7488 ≤ B) (j : Nat) :
    ((blockPlan B lo).log j).length = 1 ∧ volume ((blockPlan B lo).log j) = 1536 := by
  have one : movers highRows = [⟨core s0 .B,5,13,44,9,68⟩] := by rfl
  simp only [Scene.log,blockPlan,one,List.map_cons,List.map_nil,volume,List.sum_cons,List.sum_nil]
  exact ⟨rfl,rfl⟩

-- Fragmentation between reads, with ordered contiguous inputs required
-- ONLY at their actual read events, cannot improve the whole-copy wall.
theorem noIdleGain (N B M T : Nat) (lo : 7488 ≤ B) (hi : B < 7744) :
    Readable N B M T ↔ Whole N B M T := by
  rw [wholeExact N B M T lo hi]
  constructor
  · rintro ⟨u,ok,m,t⟩
    have count := (splitExact N B M T lo hi).mp ⟨u,m,t⟩
    have bound := accumulate (log := u.log) (price := volume) (N := N)
      (fun _ l => readCharge ok l hi)
    rw [Nat.mul_comm] at bound
    exact ⟨count.1,Nat.le_trans bound t⟩
  · rintro ⟨m,t⟩
    obtain ⟨u,ok,h,q⟩ := rigidSupply (blockPlan B lo) (uncut B lo) N 1 1536 (blockPrice B lo)
    rw [Nat.mul_one] at h
    rw [Nat.mul_comm] at q
    exact ⟨u,ok,Nat.le_trans h m,Nat.le_trans q t⟩

theorem readGap (N B M T : Nat) (pos : 1 ≤ N) (lo : 7488 ≤ B) (hi : B < 7744) :
    (Scatter.Feasible N B M T ∧ ¬ Readable N B M T ∧ ¬ Remat N B) ↔
    N ≤ M ∧ N*(7744-B) ≤ T ∧ T < 1536*N := by
  rw [noIdleGain N B M T lo hi,threeWay N B M T pos lo hi]

-- With no copies the scatter model has exactly the same threshold as
-- rematerialization. This includes capacities below the live-set floor.
theorem silent (N B : Nat) (pos : 1 ≤ N) : Scatter.Feasible N B 0 0 ↔ Remat N B := by
  rw [pureExact N B pos]
  refine ⟨?_,free N B⟩
  rintro ⟨u,_,cost⟩
  apply Nat.le_of_not_gt
  intro small
  have min : ∀ j < N, 1 ≤ volume (u.log j) := by
    intro j l
    have d := columnDebt u l s0
    have a := billed (u.log j)
    simp only [debt,stride,unit] at d
    omega
  have := accumulate (N := N) (log := u.log) (price := volume) min
  omega

-- On the original N+1-point fronts one explicit split witness dominates
-- every whole-copy budget, not just one of the two extreme points.
def offer (N B : Nat) := N*(2304-3*(B-6784))

theorem mixedBreak (N B : Nat) (h : River.Band B) :
    Scatter.Feasible N B (4*N) (offer N B) ∧
    ∀ m t, Whole N B m t → 4*N ≤ m ∧ offer N B + 2304*N ≤ t := by
  refine ⟨fourSupply N B h,?_⟩
  intro m t ok
  obtain ⟨k,le,count,price⟩ := (River.exactBand h N m t).mp ok
  unfold River.countAt at count
  refine ⟨by omega,?_⟩
  unfold offer River.costAt at *
  by_cases cut : B < 6848
  · have a := Nat.mul_le_mul_left N (show 2304-3*(B-6784) ≤ 2304 by omega)
    simp only [cut,ite_true] at price
    omega
  · have a := Nat.mul_le_mul_left N (show 2304-3*(B-6784) ≤ 2112 by omega)
    simp only [cut,ite_false] at price
    omega

theorem mixedSeparation (N B : Nat) (pos : 1 ≤ N) (h : River.Band B) :
    Scatter.Feasible N B (4*N) (offer N B) ∧ ¬ Whole N B (4*N) (offer N B) ∧ ¬ Remat N B := by
  obtain ⟨s,wall⟩ := mixedBreak N B h
  refine ⟨s,?_,?_⟩
  · intro whole
    have := wall _ _ whole
    omega
  · rw [pureExact N B pos]
    unfold River.Band at h
    omega

end Scatter
#print axioms Scatter.checkedOrdered
#print axioms Scatter.noIdleGain
#print axioms Scatter.readGap
#print axioms Scatter.silent
#print axioms Scatter.mixedBreak
#print axioms Scatter.mixedSeparation
