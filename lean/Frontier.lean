import Walls

namespace Diamond
open Stage

-- C excludes the fixed input page. Budgets count whole relocations and
-- their actual payload bytes. Each row is jointly attainable on the DAG.
def Fits (C M T : Nat) : Prop :=
  96 ≤ C ∧
  (if 120 ≤ C then True
   else if 116 ≤ C then 1 ≤ M ∧ 1536 ≤ T
   else if 115 ≤ C then 2 ≤ M ∧ 1600 ≤ T
   else if 111 ≤ C then 2 ≤ M ∧ 3008 ≤ T
   else if 110 ≤ C then 3 ≤ M ∧ 3072 ≤ T
   else if 108 ≤ C then 3 ≤ M ∧ 4416 ≤ T
   else if 107 ≤ C then 4 ≤ M ∧ 4480 ≤ T
   else if 106 ≤ C then (4 ≤ M ∧ 5760 ≤ T) ∨ (5 ≤ M ∧ 4544 ≤ T)
   else if 105 ≤ C then (4 ≤ M ∧ 5760 ≤ T) ∨ (6 ≤ M ∧ 4608 ≤ T)
   else 4 ≤ M ∧ 5760 ≤ T)

private theorem arithmetic {C M T a b c d x y z : Nat}
    (f : 96 ≤ C) (m : a+b+c+d+x+y+z ≤ M)
    (t : 64*(24*a+23*b+22*c+21*d+x+y+z) ≤ T)
    (l0 : 120 ≤ C ∨ 1 ≤ a) (l1 : 115 ≤ C ∨ 1 ≤ b)
    (l2 : 110 ≤ C ∨ 1 ≤ c) (l3 : 105 ≤ C ∨ 1 ≤ d)
    (u1 : a=1 → b=0 → 116 ≤ C+x)
    (u2 : a=1 → c=0 → 111 ≤ C+x)
    (u3 : a=1 → b=1 → c=1 → d=0 → 108 ≤ C+x+y+z) : Fits C M T := by
  refine ⟨f,?_⟩
  split
  · trivial
  rename_i small
  have ha := l0.resolve_left small
  split
  · omega
  split
  · by_cases aa : a = 1
    · by_cases bb : b = 0
      · have := u1 aa bb; omega
      · omega
    · omega
  rename_i small1
  have hb := l1.resolve_left small1
  split
  · omega
  split
  · by_cases aa : a = 1
    · by_cases cc : c = 0
      · have := u2 aa cc; omega
      · omega
    · omega
  rename_i small2
  have hc := l2.resolve_left small2
  split
  · omega
  have dichotomy : (4 ≤ M ∧ 5760 ≤ T) ∨ (d = 0 ∧ 111 ≤ M+C ∧ 64*177 ≤ T+64*C) := by
    by_cases low : a=1 ∧ b=1 ∧ c=1 ∧ d=0
    · obtain ⟨aa,bb,cc,dd⟩ := low
      have := u3 aa bb cc dd
      right; omega
    · left; omega
  split
  · omega
  split
  · omega
  split <;> omega

-- All the premises of the arithmetic lemma are proved from Exec alone.
theorem necessary {C M T : Nat} (s : Exec C) (m : s.log.length ≤ M) (t : 64*payload s.log ≤ T) :
    Fits C M T := by
  obtain ⟨num,bytes⟩ := ledger s.log
  exact arithmetic (floor s) (Nat.le_trans num m) (Nat.le_trans (Nat.mul_le_mul_left 64 bytes) t)
    (mandatory s s0) (mandatory s s1) (mandatory s s2) (mandatory s s3)
    (forkCut s s1 (.inl rfl)) (forkCut s s2 (.inr rfl)) (joinCut s)

-- The two excluded corners are statements about the whole graph, not
-- assumptions on projected bits. The graph may be recomputed arbitrarily.
theorem mixed105 (s : Exec 105) (few : s.log.length ≤ 5) : 5760 ≤ 64*payload s.log := by
  have p := necessary s few (Nat.le_refl _)
  simp [Fits] at p
  exact p

theorem mixed106 (s : Exec 106) (few : s.log.length ≤ 4) : 5760 ≤ 64*payload s.log := by
  have p := necessary s few (Nat.le_refl _)
  simp [Fits] at p
  exact p

end Diamond
#print axioms Diamond.necessary
#print axioms Diamond.mixed105
#print axioms Diamond.mixed106
