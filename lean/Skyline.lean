import Scaling

namespace River
variable {N B M T : Nat}

def Pareto (N B M T : Nat) := Feasible N B M T ∧
  ∀ m t, Feasible N B m t → m ≤ M → t ≤ T → m = M ∧ t = T

theorem skyline (h : Band B) (N M T : Nat) : Pareto N B M T ↔
    ∃ k ≤ N, M = countAt N B k ∧ T = costAt N B k := by
  constructor
  · rintro ⟨f,minimal⟩
    obtain ⟨k,l,m,t⟩ := (exactBand h N M T).mp f
    obtain ⟨a,b⟩ := minimal _ _ (includeSerial (serialPoint h l)) m t
    exact ⟨k,l,a.symm,b.symm⟩
  · rintro ⟨k,l,rfl,rfl⟩
    refine ⟨includeSerial (serialPoint h l),?_⟩
    intro m t f mc tc
    obtain ⟨i,le,mi,ti⟩ := (exactBand h N m t).mp f
    rcases Nat.lt_trichotomy i k with lt|eq|gt
    · have := strictTrade B lt l; omega
    · subst i; omega
    · have := strictTrade B gt le; omega

-- Feasible means upper budgets. At a nondominated point no witness
-- can leave either budget slack, including the serial construction.
theorem exactWitness (h : Band B) {k : Nat} (l : k ≤ N) :
    ∃ p, Certified p N B ∧ (merged p N).length = countAt N B k ∧ bytes (merged p N) = costAt N B k := by
  obtain ⟨p,good,m,t⟩ := serialPoint h l
  have minimal := (skyline h N (countAt N B k) (costAt N B k)).mpr ⟨k,l,rfl,rfl⟩
  exact ⟨p,good,minimal.2 _ _ (includeSerial ⟨p,good,Nat.le_refl _,Nat.le_refl _⟩) m t⟩

def BestCount (s : Run N B) := ∀ r : Run N B, s.log.length ≤ r.log.length
def BestCost (s : Run N B) := ∀ r : Run N B, bytes s.log ≤ bytes r.log

private theorem bound (h : Band B) (s : Run N B) :
    ∃ k ≤ N, countAt N B k ≤ s.log.length ∧ costAt N B k ≤ bytes s.log :=
  (exactBand h N _ _).mp ⟨s,Nat.le_refl _,Nat.le_refl _⟩

theorem countOpt (h : Band B) (s : Run N B) : BestCount s ↔ s.log.length = 4*N := by
  constructor
  · intro opt
    obtain ⟨k,l,m,_⟩ := bound h s
    obtain ⟨r,a,_⟩ := includeSerial (serialPoint h (Nat.zero_le N))
    have := opt r
    simp [countAt] at a m
    omega
  · intro eq r
    obtain ⟨_,_,m,_⟩ := bound h r
    unfold countAt at m
    omega

theorem costOpt (h : Band B) (s : Run N B) : BestCost s ↔ bytes s.log = costAt N B N := by
  constructor
  · intro opt
    obtain ⟨k,l,_,t⟩ := bound h s
    obtain ⟨r,_,a⟩ := includeSerial (serialPoint h (Nat.le_refl N))
    have := opt r
    rcases Nat.lt_or_eq_of_le l with lt|eq
    · have := strictTrade B lt (Nat.le_refl N); omega
    · subst k; omega
  · intro eq r
    obtain ⟨k,l,_,t⟩ := bound h r
    rcases Nat.lt_or_eq_of_le l with lt|e
    · have := strictTrade B lt (Nat.le_refl N); omega
    · subst k; omega

-- The constants below are attained, not just consequences of comparing
-- potentially loose inequalities with no schedules realizing them.
theorem endpoints (h : Band B) (N : Nat) : ∃ a b : Run N B,
    BestCount a ∧ BestCost b ∧ bytes a.log = 5760*N ∧ b.log.length = countAt N B N := by
  obtain ⟨p,cp,mp,tp⟩ := exactWitness h (Nat.zero_le N)
  obtain ⟨q,cq,mq,tq⟩ := exactWitness h (Nat.le_refl N)
  obtain ⟨a,ea⟩ := stitch cp
  obtain ⟨b,eb⟩ := stitch cq
  refine ⟨a,b,(countOpt h a).mpr ?_,(costOpt h b).mpr ?_,?_,?_⟩
  · rw [ea,mp]; simp [countAt]
  · rw [eb,tq]
  · rw [ea,tp]; simp [costAt]
  · rw [eb,mq]

theorem linearGap (h : Band B) {a b : Run N B} (ca : BestCount a) (cb : BestCost b) :
    a.log.length + (if B < 6848 then 2*N else N) ≤ b.log.length ∧
    bytes b.log + (if B < 6848 then 1152*N else 1216*N) ≤ bytes a.log := by
  have am := (countOpt h a).mp ca
  have bt := (costOpt h b).mp cb
  obtain ⟨i,li,mi,ti⟩ := bound h a
  obtain ⟨j,lj,mj,tj⟩ := bound h b
  by_cases e : B < 6848 <;> simp [countAt,costAt,e] at mi ti mj tj bt ⊢ <;> omega

theorem separation (h : Band B) (positive : 1 ≤ N) (s : Run N B) :
    ¬ (BestCount s ∧ BestCost s) := by
  rintro ⟨a,b⟩
  have g := (linearGap h a b).1
  split at g <;> omega

end River
#print axioms River.skyline
#print axioms River.exactWitness
#print axioms River.countOpt
#print axioms River.costOpt
#print axioms River.endpoints
#print axioms River.linearGap
#print axioms River.separation
