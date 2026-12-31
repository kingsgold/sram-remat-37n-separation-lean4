import Wire

namespace Scatter
open Diamond

-- Above the wall the zero-move r06 clock is already sufficient.
private def staticLayout : Layout := fun r => still (fixed (64*r.src))
private abbrev staticRows := plan120.map River.prepare
private theorem validStatic : Scatter.accepted (fixed 7680) staticLayout staticRows = true := by decide +kernel
private theorem noMovers : movers staticRows = [] := by rfl

def clear (B : Nat) (lo : 7744 ≤ B) : Scene B where
  rows := staticRows
  plan := staticLayout
  cap := fixed 7680
  d := 0
  hd := by decide
  enough := by change 7680 ≤ B-64; omega
  timing := by
    have pass := River.pass120
    simp only [Diamond.accepted,Bool.and_eq_true] at pass
    exact ⟨River.ready120,120,pass.1.1,by decide⟩
  tested := validStatic

theorem free (N B : Nat) (lo : 7744 ≤ B) : Scatter.Feasible N B 0 0 := by
  have zero (j : Nat) : ((clear B lo).log j).length = 0 ∧ volume ((clear B lo).log j) = 0 := by
    simp [Scene.log,clear,noMovers,volume]
  simpa using Scatter.realize (clear B lo) N 0 0 zero

theorem prefixSupply (N B : Nat) (lo : 7488 ≤ B) (hi : B < 7744) :
    Scatter.Feasible N B N (N*(7744-B)) := by
  simpa using Scatter.realize (upper B lo hi) N 1 (7744-B) (priceHigh B lo hi)

theorem fourSupply (N B : Nat) (b : River.Band B) :
    Scatter.Feasible N B (4*N) (N*(2304-3*(B-6784))) := by
  rw [Nat.mul_comm 4 N]
  exact Scatter.realize (middle B b) N _ _ (priceMixed B b)

theorem raise {N B m t M T : Nat} (h : Scatter.Feasible N B m t) (cm : m ≤ M) (ct : t ≤ T) :
    Scatter.Feasible N B M T := by
  obtain ⟨s,num,pay⟩ := h
  exact ⟨s,Nat.le_trans num cm,Nat.le_trans pay ct⟩

theorem splitExact (N B M T : Nat) (lo : 7488 ≤ B) (hi : B < 7744) :
    Scatter.Feasible N B M T ↔ N ≤ M ∧ N*(7744-B) ≤ T := by
  constructor
  · intro h
    have p := lower h (by omega) hi
    simpa [Nat.sub_eq_zero_of_le (show 7424 ≤ B by omega), Nat.sub_eq_zero_of_le (show 7104 ≤ B by omega),
      Nat.sub_eq_zero_of_le (show 6784 ≤ B by omega)] using p
  · rintro ⟨num,pay⟩
    exact raise (prefixSupply N B lo hi) num pay

end Scatter
#print axioms Scatter.free
#print axioms Scatter.prefixSupply
#print axioms Scatter.fourSupply
#print axioms Scatter.raise
#print axioms Scatter.splitExact
