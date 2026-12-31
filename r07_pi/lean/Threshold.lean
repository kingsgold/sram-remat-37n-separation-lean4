import Supply

namespace Scatter

-- The whole-copy relaxation already permits overlapping shifts and
-- unlimited recomputation. River's matching serial witnesses reserve
-- both addresses. Thus both interpretations have the same budgets.
abbrev Whole := River.Feasible
def Remat (N B : Nat) := River.Feasible N B 0 0

private theorem atLeastOne {B m t : Nat} (hi : B < 7744) (h : Diamond.Fits (B/64-1) m t) :
    1 ≤ m ∧ 1536 ≤ t := by
  unfold Diamond.Fits at h
  obtain ⟨_,p⟩ := h
  split at p
  · omega
  split at p
  · exact p
  split at p
  · omega
  split at p
  · omega
  split at p
  · omega
  split at p
  · omega
  split at p
  · omega
  split at p
  · omega
  split at p <;> omega

private theorem charged {N B m t : Nat} (hi : B < 7744) (h : River.Sum B N m t) :
    N ≤ m ∧ 1536*N ≤ t := by
  induction h with
  | nil => simp
  | next _ f ih =>
    have b := atLeastOne hi f
    omega

private theorem copies (N B : Nat) (lo : 7488 ≤ B) : River.Sum B N N (1536*N) := by
  induction N with
  | zero => exact River.Sum.nil
  | succ n ih =>
    have f : Diamond.Fits (B/64-1) 1 1536 := by
      unfold Diamond.Fits
      refine ⟨by omega,?_⟩
      split
      · trivial
      split
      · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
      · omega
    rw [Nat.mul_succ]
    exact River.Sum.next ih f

theorem wholeExact (N B M T : Nat) (lo : 7488 ≤ B) (hi : B < 7744) :
    Whole N B M T ↔ N ≤ M ∧ 1536*N ≤ T := by
  rw [Whole,River.convolution]
  constructor
  · rintro ⟨m,t,h,m',t'⟩
    have p := charged hi h
    omega
  · rintro ⟨m,t⟩
    exact ⟨_,_,copies N B lo,m,t⟩

theorem pureExact (N B : Nat) (pos : 1 ≤ N) : Remat N B ↔ 7744 ≤ B := by
  rw [Remat,River.convolution]
  constructor
  · rintro ⟨m,t,h,m',_⟩
    apply Nat.le_of_not_gt
    intro small
    have p := charged small h
    omega
  · intro room
    suffices River.Sum B N 0 0 from ⟨0,0,this,Nat.le_refl _,Nat.le_refl _⟩
    have ok : Diamond.Fits (B/64-1) 0 0 := by
      unfold Diamond.Fits
      refine ⟨by omega,?_⟩
      split
      · trivial
      · omega
    clear pos
    induction N with
    | zero => exact River.Sum.nil
    | succ n ih => exact River.Sum.next ih ok

-- Exact exclusion region, not just a pair of hand-selected upper bounds.
theorem threeWay (N B M T : Nat) (pos : 1 ≤ N) (lo : 7488 ≤ B) (hi : B < 7744) :
    (Feasible N B M T ∧ ¬ Whole N B M T ∧ ¬ Remat N B) ↔
    N ≤ M ∧ N*(7744-B) ≤ T ∧ T < 1536*N := by
  rw [splitExact N B M T lo hi,wholeExact N B M T lo hi,pureExact N B pos]
  omega

theorem oneByteEach (N : Nat) (pos : 1 ≤ N) :
    (∀ m t, Feasible N 7743 m t ↔ N ≤ m ∧ N ≤ t) ∧
    (∀ m t, Whole N 7743 m t ↔ N ≤ m ∧ 1536*N ≤ t) ∧ ¬Remat N 7743 ∧ Remat N 7744 := by
  refine ⟨?_,fun m t => wholeExact N _ m t (by decide) (by decide),?_,?_⟩
  · intro m t
    rw [splitExact N _ m t (by decide) (by decide)]
    simp
  · rw [pureExact _ _ pos]; decide
  · rw [pureExact _ _ pos]; decide

end Scatter
#print axioms Scatter.wholeExact
#print axioms Scatter.pureExact
#print axioms Scatter.threeWay
#print axioms Scatter.oneByteEach
