import Stitch

namespace River
open Diamond

theorem pass110 : accepted (plan110.map prepare) 110 3 3072 = true := by decide +kernel
theorem pass111 : accepted (plan111.map prepare) 111 2 3008 = true := by decide +kernel
theorem pass115 : accepted (plan115.map prepare) 115 2 1600 = true := by decide +kernel
theorem pass116 : accepted (plan116.map prepare) 116 1 1536 = true := by decide +kernel
theorem pass120 : accepted (plan120.map prepare) 120 0 0 = true := by decide +kernel

variable {N B M T : Nat}

private def Available (B M T : Nat) := ∃ rs, Good B rs ∧ (moves rs).length ≤ M ∧ 64*payload (moves rs) ≤ T

private theorem choose {rs c m t} (v : Ready rs) (h : accepted rs c m t = true)
    (cap : c ≤ B/64-1) (m' : m ≤ M) (t' : t ≤ T) : Available B M T := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨rs,⟨v,c,h.1.1,cap⟩,Nat.le_trans h.1.2 m',Nat.le_trans h.2 t'⟩

-- All ten old witnesses survive the change of clock and the two ports.
private theorem available (h : Fits (B/64-1) M T) : Available B M T := by
  unfold Fits at h
  obtain ⟨f,p⟩ := h
  split at p
  · exact choose ready120 pass120 (by omega) (Nat.zero_le _) (Nat.zero_le _)
  split at p
  · exact choose ready116 pass116 (by omega) p.1 p.2
  split at p
  · exact choose ready115 pass115 (by omega) p.1 p.2
  split at p
  · exact choose ready111 pass111 (by omega) p.1 p.2
  split at p
  · exact choose ready110 pass110 (by omega) p.1 p.2
  split at p
  · exact choose ready108 pass108 (by omega) p.1 p.2
  split at p
  · exact choose ready107 pass107 (by omega) p.1 p.2
  split at p
  · rcases p with e | l
    · exact choose ready96 pass96 f e.1 e.2
    · exact choose ready106 pass106 (by omega) l.1 l.2
  split at p
  · rcases p with e | l
    · exact choose ready96 pass96 f e.1 e.2
    · exact choose ready105 pass105 (by omega) l.1 l.2
  exact choose ready96 pass96 f p.1 p.2

private theorem agree {p q : Tape} {n : Nat} (h : ∀ j < n, p j = q j) : merged p n = merged q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [merged,merged,ih (fun j l => h j (by omega)),h n (by omega)]

private theorem appendPrice (p : Tape) (n : Nat) (rs : List Row) :
    bytes (merged p n ++ tagged n rs) = bytes (merged p n) + 64*payload (moves rs) := by
  simp [bytes,payload,tagged,List.sum_append,Nat.mul_add,Function.comp_def]

theorem build {n m t} (h : Sum B n m t) : River.SerialBudget n B m t := by
  induction h with
  | nil => exact ⟨fun _ => [],by simp [Certified],Nat.le_refl _,Nat.le_refl _⟩
  | @next n m t x y _ fits ih =>
    obtain ⟨p,cert,num,cost⟩ := ih
    obtain ⟨rs,good,steps,fee⟩ := available fits
    let q : Tape := fun j => if j = n then rs else p j
    have same : ∀ j < n, q j = p j := fun j l => ite_eq_right (Nat.ne_of_lt l)
    have last : q n = rs := by simp [q]
    have eq : merged q (n+1) = merged p n ++ tagged n rs := by rw [merged,agree same,last]
    refine ⟨q,?_,?_,?_⟩
    · intro j l
      by_cases e : j=n
      · rw [e,last]; exact good
      · have prior : j<n := by omega
        rw [same j prior]
        exact cert j prior
    · rw [eq,List.length_append,tagged,List.length_map]
      exact Nat.add_le_add num steps
    · rw [eq,appendPrice]
      exact Nat.add_le_add cost fee

theorem strictUpper (h : Budget N B M T) : River.SerialBudget N B M T := by
  obtain ⟨m,t,steps,mc,tc⟩ := h
  obtain ⟨p,good,a,b⟩ := build steps
  exact ⟨p,good,Nat.le_trans a mc,Nat.le_trans b tc⟩

theorem includeSerial (h : River.SerialBudget N B M T) : Feasible N B M T := by
  obtain ⟨p,good,a,b⟩ := h
  obtain ⟨s,eq⟩ := stitch good
  exact ⟨s,by rw [eq]; exact a,by rw [eq]; exact b⟩

-- The equality covers arbitrary byte capacities, not only the two mixed bands.
theorem convolution (N B M T : Nat) : Feasible N B M T ↔ Budget N B M T :=
  ⟨lower,fun h => includeSerial (strictUpper h)⟩

theorem noInterleavingGain (N B M T : Nat) : Feasible N B M T ↔ River.SerialBudget N B M T :=
  ⟨fun h => strictUpper (lower h),includeSerial⟩

end River
#print axioms River.pass110
#print axioms River.pass111
#print axioms River.pass115
#print axioms River.pass116
#print axioms River.pass120
#print axioms River.build
#print axioms River.strictUpper
#print axioms River.includeSerial
#print axioms River.convolution
#print axioms River.noInterleavingGain
