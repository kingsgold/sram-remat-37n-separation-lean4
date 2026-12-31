import Gap.Unbounded

/- A global run can be projected to pairwise disjoint tagged occurrences.
   Only live-to-live address changes are required in the log. Overcharging,
   temporary scratch, cross-tag constraints and free recomputation cannot
   weaken the lower bounds. Upper constructions here are in the product
   model; concrete connected schedules are checked separately. -/
namespace Gap.Batch
open Unbounded Unbounded.Op

structure Event where
  op : Op
  obj : Block
  time : Nat

structure Run (u C : Nat) where
  m : Movable u C
  log : List Event
  charged : ∀ {k i t}, m.has k i → During i t → During i (t+1) →
    m.addr k i t ≠ m.addr k i (t+1) → Event.mk k i t ∈ log

def cost (u : Nat) (es : List Event) : Nat := (es.map fun x => size u x.op).sum

def forced (u C : Nat) : Nat := if C < 5*u then 1 else 0

def fee (u C : Nat) : Nat := if C < 5*u then u else 0

private def freeze {u C : Nat} (m : Movable u C) (k : Op) (i : Block) : Block :=
  {i with pos := m.addr k i i.born}

private theorem invariant {u C : Nat} (s : Run u C) (empty : s.log = [])
    {k i} (h : s.m.has k i) (t : Nat) (occ : During i t) :
    s.m.addr k i i.born = s.m.addr k i t := by
  induction t with
  | zero =>
    have e : i.born = 0 := by unfold During at occ; omega
    rw [e]
  | succ t ih =>
    by_cases eq : i.born = t + 1
    · rw [eq]
    have prev : During i t := by unfold During at *; omega
    apply Eq.trans (ih prev)
    apply Classical.byContradiction
    intro change
    have paid := s.charged h prev occ change
    simp [empty] at paid

-- Derive stationarity from the charge rule and the empty log.
theorem zeroFreezes {u C : Nat} (s : Run u C) (empty : s.log = []) : Nonempty (Schedule u C) := by
  refine ⟨{has := fun k j => ∃ i, s.m.has k i ∧ freeze s.m k i = j
           valid := ?_, bound := ?_, separate := ?_, use := ?_, sink := ?_}⟩
  · rintro k _ ⟨i, hi, rfl⟩
    change i.born ≤ i.last
    exact s.m.valid hi
  · rintro k _ ⟨i, hi, rfl⟩
    change s.m.addr k i i.born + size u k ≤ C
    exact s.m.bound hi ⟨Nat.le_refl _, s.m.valid hi⟩
  · rintro k l _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ diff
    have neq : k ≠ l ∨ i ≠ j := by
      by_cases e : k = l
      · subst l
        exact .inr fun f => by subst j; simp at diff
      exact .inl e
    change i.born ≤ j.last → j.born ≤ i.last →
      Sep (s.m.addr k i i.born) (size u k) (s.m.addr l j j.born) (size u l)
    intro a b
    have iv := s.m.valid hi
    have jv := s.m.valid hj
    have ii : During i (max i.born j.born) := by unfold During; omega
    have jj : During j (max i.born j.born) := by unfold During; omega
    rw [invariant s empty hi _ ii, invariant s empty hj _ jj]
    exact s.m.separate hi hj neq ii jj
  · rintro k _ l ⟨i, hi, rfl⟩ mem
    obtain ⟨j, hj, read⟩ := s.m.use l hi mem
    exact ⟨_, ⟨j, hj, rfl⟩, read⟩
  · obtain ⟨g, hg⟩ := s.m.sink
    exact ⟨_, g, hg, rfl⟩

theorem bill {u C : Nat} (s : Run u C) :
    4*u ≤ C ∧ forced u C ≤ s.log.length ∧ fee u C ≤ cost u s.log := by
  refine ⟨(movableSharp u C).mp ⟨s.m⟩, ?_⟩
  unfold forced fee
  split
  · rename_i short
    cases eq : s.log with
    | nil => exact absurd ((sharp u C).mp (zeroFreezes s eq)) (Nat.not_le_of_lt short)
    | cons e tail =>
      have large : u ≤ size u e.op := by cases e.op <;> simp [size] <;> omega
      simp [cost]
      omega
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private def staticRun {u C : Nat} (s : Schedule u C) : Run u C where
  m := {has := s.has, valid := s.valid, use := s.use, sink := s.sink
        addr := fun _ i _ => i.pos
        bound := fun h _ => s.bound h
        separate := by
          intro k l i j t hi hj diff ai aj
          unfold During at *
          exact s.separate hi hj diff (by omega) (by omega)}
  log := []
  charged := by simp

private def plan (u : Nat) : Op → Block
  | H => ⟨0,1,0⟩
  | A => ⟨1,4,3*u⟩
  | P => ⟨2,3,0⟩
  | B => ⟨3,6,2*u⟩
  | D => ⟨4,5,0⟩
  | E => ⟨5,6,2*u⟩
  | F => ⟨6,7,0⟩
  | G => ⟨7,7,u⟩

private def loc (u : Nat) (k : Op) (t : Nat) : Nat :=
  if k = B ∧ 4 < t then u else (plan u k).pos

private theorem apart (u t : Nat) (k l : Op) (diff : k ≠ l)
    (a : During (plan u k) t) (b : During (plan u l) t) :
    Sep (loc u k t) (size u k) (loc u l t) (size u l) := by
  by_cases late : 4 < t <;> cases k <;> cases l <;>
    simp [During, loc, plan, size, Sep, late] at diff a b ⊢ <;> omega

private def shiftRun {u C : Nat} (h : 4*u ≤ C) : Run u C where
  m := {has := fun k i => i = plan u k
        valid := by intro k i ei; subst i; cases k <;> simp [plan]
        use := by
          intro k i l ei mem
          subst i
          refine ⟨plan u l, rfl, ?_⟩
          cases k <;> cases l <;> simp [parents, Reads, plan] at *
        sink := ⟨plan u G, rfl⟩
        addr := fun k _ t => loc u k t
        bound := by
          intro k i t _ _
          by_cases late : 4 < t <;> cases k <;> simp [size, loc, plan, late] <;> omega
        separate := by
          intro k l i j t ei ej distinct ai aj
          subst i j
          exact apart u t k l (fun eq => by subst l; simp at distinct) ai aj}
  log := [⟨B, plan u B, 4⟩]
  charged := by
    intro k i t ei _ _ change
    change i = plan u k at ei
    change loc u k t ≠ loc u k (t+1) at change
    by_cases eq : k = B
    · subst k i
      have et : t = 4 := by
        by_cases a : 4 < t <;> by_cases b : 4 < t+1 <;> simp [loc,a,b] at change <;> omega
      subst t
      simp
    · simp [loc,eq] at change

-- Both copies of B and the sole other surviving object D fit during the move.
theorem transferSpace (u : Nat) :
    Sep 0 u (2*u) u ∧ Sep 0 u u u ∧ Sep u u (2*u) u ∧ 2*u+u ≤ 4*u := by
  unfold Sep
  omega

theorem attain {u C : Nat} (h : 4*u ≤ C) :
    ∃ s : Run u C, s.log.length = forced u C ∧ cost u s.log = fee u C := by
  by_cases short : C < 5*u
  · exact ⟨shiftRun h, by simp [shiftRun, forced, short], by simp [shiftRun, cost, fee, size, short]⟩
  · obtain ⟨s⟩ := (sharp u C).mpr (by omega)
    exact ⟨staticRun s, by simp [staticRun, forced, short], by simp [staticRun, cost, fee, short]⟩

-- Resources of distinct tagged occurrences are charged once to their own log.
inductive Product (C : Nat) : List Nat → Nat → Nat → Prop where
  | nil : Product C [] 0 0
  | cons {u us m b} (s : Run u C) (tail : Product C us m b) :
      Product C (u::us) (s.log.length + m) (cost u s.log + b)

def copies (us : List Nat) (C : Nat) := (us.map (fun u => forced u C)).sum
def payload (us : List Nat) (C : Nat) := (us.map (fun u => fee u C)).sum

theorem additive {us : List Nat} {C m b : Nat} (run : Product C us m b) :
    (∀ u ∈ us, 4*u ≤ C) ∧ copies us C ≤ m ∧ payload us C ≤ b := by
  induction run with
  | nil => simp [copies, payload]
  | cons s _ ih =>
    obtain ⟨h, n, p⟩ := bill s
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨h, ih.1⟩
    · simpa [copies] using Nat.add_le_add n ih.2.1
    · simpa [payload] using Nat.add_le_add p ih.2.2

theorem exactBudget (us : List Nat) (C M T : Nat) :
    (∃ m b, Product C us m b ∧ m ≤ M ∧ b ≤ T) ↔
    (∀ u ∈ us, 4*u ≤ C) ∧ copies us C ≤ M ∧ payload us C ≤ T := by
  constructor
  · rintro ⟨m,b,r,mc,bc⟩
    obtain ⟨h, n, p⟩ := additive r
    exact ⟨h, Nat.le_trans n mc, Nat.le_trans p bc⟩
  · rintro ⟨h,n,p⟩
    refine ⟨copies us C, payload us C, ?_, n, p⟩
    clear n p
    induction us with
    | nil => exact Product.nil
    | cons u us ih =>
      simp only [List.forall_mem_cons] at h
      obtain ⟨s, ns, ps⟩ := attain h.1
      simpa [copies, payload, ns, ps] using Product.cons s (ih h.2)

end Gap.Batch
#print axioms Gap.Batch.zeroFreezes
#print axioms Gap.Batch.bill
#print axioms Gap.Batch.transferSpace
#print axioms Gap.Batch.attain
#print axioms Gap.Batch.additive
#print axioms Gap.Batch.exactBudget
