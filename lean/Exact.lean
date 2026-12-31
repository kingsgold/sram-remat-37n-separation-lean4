import Serial

namespace Diamond

-- Two extreme semantics: an actual serial row certificate with all
-- transient allocations, versus a relaxation with arbitrary new versions,
-- simultaneous births, and no transient allocation constraint.
def SerialBudget (C M T : Nat) : Prop :=
  ∃ rs c m t, Serial rs ∧ accepted rs c m t = true ∧ c ≤ C ∧ m ≤ M ∧ t ≤ T

def LooseBudget (C M T : Nat) : Prop :=
  ∃ s : Exec C, s.log.length ≤ M ∧ 64*payload s.log ≤ T

theorem includeSerial {C M T : Nat} (h : SerialBudget C M T) : LooseBudget C M T := by
  obtain ⟨rs,c,m,t,_,ok,hc,hm,ht⟩ := h
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨yes,num⟩,bytes⟩ := ok
  obtain ⟨s,e⟩ := realize yes hc
  exact ⟨s,by rw [e]; exact Nat.le_trans num hm,by rw [e]; exact Nat.le_trans bytes ht⟩

theorem construct {C M T : Nat} (h : Fits C M T) : SerialBudget C M T := by
  unfold Fits at h
  obtain ⟨floor,p⟩ := h
  split at p
  · exact ⟨_,_,_,_,seq120,pass120,by omega,Nat.zero_le _,Nat.zero_le _⟩
  split at p
  · exact ⟨_,_,_,_,seq116,pass116,by omega,p⟩
  split at p
  · exact ⟨_,_,_,_,seq115,pass115,by omega,p⟩
  split at p
  · exact ⟨_,_,_,_,seq111,pass111,by omega,p⟩
  split at p
  · exact ⟨_,_,_,_,seq110,pass110,by omega,p⟩
  split at p
  · exact ⟨_,_,_,_,seq108,pass108,by omega,p⟩
  split at p
  · exact ⟨_,_,_,_,seq107,pass107,by omega,p⟩
  split at p
  · rcases p with heavy | light
    · exact ⟨_,_,_,_,seq96,pass96,floor,heavy⟩
    · exact ⟨_,_,_,_,seq106,pass106,by omega,light⟩
  split at p
  · rcases p with heavy | light
    · exact ⟨_,_,_,_,seq96,pass96,floor,heavy⟩
    · exact ⟨_,_,_,_,seq105,pass105,by omega,light⟩
  exact ⟨_,_,_,_,seq96,pass96,floor,p⟩

theorem exactLoose (C M T : Nat) : LooseBudget C M T ↔ Fits C M T := by
  constructor
  · rintro ⟨s,m,t⟩
    exact necessary s m t
  · exact fun h => includeSerial (construct h)

theorem exactSerial (C M T : Nat) : SerialBudget C M T ↔ Fits C M T :=
  ⟨fun h => (exactLoose C M T).mp (includeSerial h),construct⟩

theorem noRematGain (C M T : Nat) : LooseBudget C M T ↔ SerialBudget C M T := by
  rw [exactLoose,exactSerial]

-- Interpret total bytes, including one pinned page and any unused tail.
def SRAM (B M T : Nat) : Prop := LooseBudget (B / 64 - 1) M T

theorem bytes6784 (M T : Nat) : SRAM 6784 M T ↔
    (4 ≤ M ∧ 5760 ≤ T) ∨ (6 ≤ M ∧ 4608 ≤ T) := by
  simp [SRAM,exactLoose,Fits]

theorem bytes6848 (M T : Nat) : SRAM 6848 M T ↔
    (4 ≤ M ∧ 5760 ≤ T) ∨ (5 ≤ M ∧ 4544 ≤ T) := by
  simp [SRAM,exactLoose,Fits]

end Diamond
#print axioms Diamond.includeSerial
#print axioms Diamond.construct
#print axioms Diamond.exactLoose
#print axioms Diamond.exactSerial
#print axioms Diamond.noRematGain
#print axioms Diamond.bytes6784
#print axioms Diamond.bytes6848
