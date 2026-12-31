import Skyline

namespace River

/- p is a symbolic dispatch cost in byte-equivalent units. This is not
   a hardware timing measurement. Compare feasible JOINT budgets. -/
def Winner (N B p M T : Nat) := Feasible N B M T ∧
  ∀ m t, Feasible N B m t → p*M+T ≤ p*m+t

variable {N B p M T : Nat}

private theorem fix {a b : Nat} (hp : 0 < p) (x : a ≤ M) (y : b ≤ T)
    (cheap : p*M + T ≤ p*a + b) : M = a ∧ T = b := by
  have l := Nat.mul_le_mul_left p x
  by_cases h : M = a
  · omega
  have f := Nat.mul_le_mul_left p (show a+1 ≤ M by omega)
  rw [Nat.mul_add,Nat.mul_one] at f
  omega

private theorem certify {a b : Nat} (achieved : Feasible N B a b)
    (unique : ∀ m t, Feasible N B m t → p*m+t ≤ p*a+b → m=a ∧ t=b) :
    Winner N B p M T ↔ M=a ∧ T=b := by
  constructor
  · rintro ⟨ok,h⟩
    exact unique M T ok (h _ _ achieved)
  · rintro ⟨rfl,rfl⟩
    refine ⟨achieved,?_⟩
    intro m t h
    rcases Nat.le_total (p*M+T) (p*m+t) with e|e
    · exact e
    · obtain ⟨rfl,rfl⟩ := unique m t h e
      exact Nat.le_refl _

theorem heavyWins (h : Band B) (low : B < 6848) (hp : 576 < p) (N M T : Nat) :
    Winner N B p M T ↔ M=4*N ∧ T=5760*N := by
  apply certify
  · simpa [countAt,costAt] using includeSerial (serialPoint h (Nat.zero_le N))
  intro m t f cheap
  obtain ⟨k,l,a,b⟩ := (exactBand h N m t).mp f
  simp [countAt,costAt,low] at a b
  have step := Nat.mul_le_mul_right (2*k) (show 577 ≤ p by omega)
  have pay := Nat.mul_le_mul_left p a
  rw [Nat.mul_add] at pay
  exact fix (by omega) (by omega) (by omega) cheap

theorem lightWins (h : Band B) (high : 6848 ≤ B) (pos : 0 < p) (hp : p < 1216) (N M T : Nat) :
    Winner N B p M T ↔ M=5*N ∧ T=4544*N := by
  apply certify
  · have q := includeSerial (serialPoint h (Nat.le_refl N))
    have a : countAt N B N = 5*N := by unfold countAt; split <;> omega
    have b : costAt N B N = 4544*N := by unfold costAt; split <;> omega
    rwa [a,b] at q
  intro m t f cheap
  obtain ⟨k,l,a,b⟩ := (exactBand h N m t).mp f
  simp [countAt,costAt,Nat.not_lt_of_ge high] at a b
  have step := Nat.mul_le_mul_right (N-k) (show p ≤ 1215 by omega)
  have pay := Nat.mul_le_mul_left p a
  have splitCost : p*(5*N) = p*(4*N+k)+p*(N-k) := by
    rw [←Nat.mul_add,show 4*N+k+(N-k)=5*N by omega]
  exact fix pos (by omega) (by omega) cheap

theorem oneByte (N p : Nat) (lo : 576 < p) (hi : p < 1216) :
    (∀ m t, Winner N 6847 p m t ↔ m=4*N ∧ t=5760*N) ∧
    (∀ m t, Winner N 6848 p m t ↔ m=5*N ∧ t=4544*N) :=
  ⟨heavyWins (by unfold Band; decide) (by decide) lo N,
   lightWins (by unfold Band; decide) (by decide) (by omega) hi N⟩

end River
#print axioms River.heavyWins
#print axioms River.lightWins
#print axioms River.oneByte
