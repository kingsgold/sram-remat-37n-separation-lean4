import Compose

namespace River

-- k stages choose the low-payload point. All other stages minimize count.
def countAt (N B k : Nat) := 4*N + (if B < 6848 then 2*k else k)
def costAt (N B k : Nat) := 5760*N - (if B < 6848 then 1152*k else 1216*k)

def Band (B : Nat) := 6784 ≤ B ∧ B < 6912

variable {B N M T k : Nat}

private theorem one (h : Band B) (x y : Nat) : Diamond.Fits (B/64-1) x y ↔
    (4 ≤ x ∧ 5760 ≤ y) ∨ (countAt 1 B 1 ≤ x ∧ costAt 1 B 1 ≤ y) := by
  rw [←Diamond.exactBytes,Diamond.mixedIntervals B x y h.1 h.2]
  by_cases b : B < 6848 <;> simp [countAt,costAt,b]

private theorem keep (N B k : Nat) (l : k ≤ N) :
    countAt (N+1) B k = countAt N B k + 4 ∧ costAt (N+1) B k = costAt N B k + 5760 := by
  by_cases b : B < 6848 <;> simp [countAt,costAt,b] <;> omega

private theorem switch (N B k : Nat) (l : k ≤ N) :
    countAt (N+1) B (k+1) = countAt N B k + countAt 1 B 1 ∧
    costAt (N+1) B (k+1) = costAt N B k + costAt 1 B 1 := by
  by_cases b : B < 6848 <;> simp [countAt,costAt,b] <;> omega

theorem dominates (h : Band B) (p : Sum B N M T) :
    ∃ k ≤ N, countAt N B k ≤ M ∧ costAt N B k ≤ T := by
  induction p with
  | nil => exact ⟨0,Nat.le_refl _,by simp [countAt],by simp [costAt]⟩
  | @next n m t x y _ step ih =>
    obtain ⟨i,le,cm,ct⟩ := ih
    rcases (one h x y).mp step with heavy|light
    · obtain ⟨a,b⟩ := keep n B i le
      exact ⟨i,by omega,by omega,by omega⟩
    · obtain ⟨a,b⟩ := switch n B i le
      exact ⟨i+1,by omega,by omega,by omega⟩

theorem attain (h : Band B) (le : k ≤ N) : Sum B N (countAt N B k) (costAt N B k) := by
  induction N generalizing k with
  | zero =>
    have e : k = 0 := by omega
    simp only [e,countAt,costAt,Nat.mul_zero,ite_self,Nat.add_zero,Nat.sub_zero]
    exact Sum.nil
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨a,b⟩ := keep n B 0 (Nat.zero_le _)
      rw [a,b]
      exact Sum.next (ih (Nat.zero_le _)) ((one h _ _).mpr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
    | succ i =>
      have l : i ≤ n := by omega
      obtain ⟨a,b⟩ := switch n B i l
      rw [a,b]
      exact Sum.next (ih l) ((one h _ _).mpr (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩))

theorem exactBand (h : Band B) (N M T : Nat) : Feasible N B M T ↔
    ∃ k ≤ N, countAt N B k ≤ M ∧ costAt N B k ≤ T := by
  rw [convolution]
  constructor
  · rintro ⟨m,t,s,num,cost⟩
    obtain ⟨i,l,a,b⟩ := dominates h s
    exact ⟨i,l,Nat.le_trans a num,Nat.le_trans b cost⟩
  · rintro ⟨i,l,a,b⟩
    exact ⟨_,_,attain h l,a,b⟩

theorem serialPoint (h : Band B) (le : k ≤ N) :
    SerialBudget N B (countAt N B k) (costAt N B k) := build (attain h le)

theorem strictTrade {i j : Nat} (B : Nat) (lt : i < j) (le : j ≤ N) :
    countAt N B i < countAt N B j ∧ costAt N B j < costAt N B i := by
  by_cases b : B < 6848 <;> simp [countAt,costAt,b] <;> omega

end River
#print axioms River.dominates
#print axioms River.attain
#print axioms River.exactBand
#print axioms River.serialPoint
#print axioms River.strictTrade
