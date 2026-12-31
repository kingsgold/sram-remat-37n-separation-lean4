import Projection

namespace Diamond
open Gap Gap.Unbounded Gap.Unbounded.Op Stage Node Class

-- The actual charged payload, in whole pages. Each event is priced by
-- its own DAG node, not by the minimum price of its group.
def payload (xs : List Move) : Nat := (xs.map fun a => width a.node).sum

def hits (xs : List Move) (c : Class) : Nat :=
  (xs.filter (fun e => decide (cls e.node = c))).length

theorem hitPositive {e : Move} {xs : List Move} {c : Class} (m : e ∈ xs) (eq : cls e.node = c) :
    1 ≤ hits xs c := by
  have inLog : e ∈ xs.filter (fun e => decide (cls e.node = c)) := List.mem_filter.mpr ⟨m,by simp [eq]⟩
  exact List.length_pos_of_mem inLog

theorem unique {a b : Move} {xs : List Move} {c : Class} (one : hits xs c = 1)
    (ma : a ∈ xs) (ca : cls a.node = c) (mb : b ∈ xs) (cb : cls b.node = c) : a = b := by
  unfold hits at one
  have aa : a ∈ xs.filter (fun e => decide (cls e.node = c)) := List.mem_filter.mpr ⟨ma,by simp [ca]⟩
  have bb : b ∈ xs.filter (fun e => decide (cls e.node = c)) := List.mem_filter.mpr ⟨mb,by simp [cb]⟩
  obtain ⟨v,h⟩ := List.length_eq_one_iff.mp one
  rw [h] at aa bb
  exact (List.mem_singleton.mp aa).trans (List.mem_singleton.mp bb).symm

abbrev count (xs : List Move) (j : Stage) := hits xs (grp j)
abbrev tips (xs : List Move) (j : Stage) := hits xs (leaf j)

theorem ledger (xs : List Move) :
    count xs s0 + count xs s1 + count xs s2 + count xs s3 +
      tips xs s0 + tips xs s1 + tips xs s2 ≤ xs.length ∧
    24*count xs s0 + 23*count xs s1 + 22*count xs s2 + 21*count xs s3 +
      tips xs s0 + tips xs s1 + tips xs s2 ≤ payload xs := by
  induction xs with
  | nil => simp [count,tips,hits,payload]
  | cons e es ih =>
    have coreMin {j k} : unit j ≤ size (unit j) k := by cases k <;> simp [size] <;> omega
    rcases e with ⟨(⟨j,k⟩|⟨j⟩|_),t⟩
    · have m := coreMin (j := j) (k := k)
      cases j <;> simp [count,tips,hits,payload,width,cls,unit] at ih m ⊢ <;> omega
    · cases j <;> simp [count,tips,hits,payload,width,cls] at ih ⊢ <;> omega
    · simp [count,tips,hits,payload,width,cls] at ih ⊢
      omega

variable {C : Nat} {s : Exec C} {j : Stage}

theorem mandatory (s : Exec C) (j : Stage) : 5*unit j ≤ C ∨ 1 ≤ count s.log j := by
  by_cases h : C < 5*unit j
  · obtain ⟨g,hg⟩ := coreRequired s j
    obtain ⟨_,m,eq,_⟩ := windowHit h (initial s j) hg (Nat.zero_le _)
    exact .inr (hitPositive m eq)
  · exact .inl (by omega)

theorem quiet {cl : Class} (zero : hits s.log cl = 0) (lo hi : Nat) : Silent s cl lo hi := by
  intro e m eq _ _
  exact (Nat.not_le_of_lt (show hits s.log cl < 1 by omega)) (hitPositive m eq)

-- A final result cannot be rebuilt across an empty cut with just the one
-- earlier move: the new window would require a second, later event.
theorem carry {p : Nat} {g : Block} (tight : C < 5*unit j)
    (one : count s.log j = 1) (earlier : ∃ e ∈ s.log, cls e.node = grp j ∧ e.tick < p)
    (hg : s.has (core j G) g) (live : p ≤ g.last) :
    ∃ k i, s.has (core j k) i ∧ During i p := by
  apply Classical.byContradiction
  intro empty
  have fresh : Fresh s j (p+1) := by
    intro k b hb lt
    apply Nat.lt_of_not_ge
    intro ge
    exact empty ⟨k,b,hb,by unfold During; omega⟩
  have after : p+1 ≤ g.born := by
    apply Nat.le_of_not_gt
    intro lt
    exact empty ⟨G,g,hg,by unfold During; omega⟩
  obtain ⟨a,ma,ca,ta⟩ := earlier
  obtain ⟨b,mb,cb,tb,_⟩ := windowHit tight fresh hg after
  have eq := unique one ma ca mb cb
  subst b
  omega

end Diamond
#print axioms Diamond.ledger
#print axioms Diamond.mandatory
#print axioms Diamond.carry
