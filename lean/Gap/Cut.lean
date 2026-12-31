import Gap.Network

/- The cut uses pages as units. A protected page may be anywhere, not
   necessarily at a boundary. Links of an ancestry route carry a value at
   every intermediate instant even when recomputation is unrestricted. -/
namespace Gap.Cut
open Unbounded

variable {u C : Nat}

def Pins (s : Schedule u C) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, x+1 ≤ C) ∧ xs.Pairwise (fun x y => Sep x 1 y 1) ∧
  ∀ {k i}, s.has k i → ∀ x ∈ xs, Sep i.pos (size u k) x 1

private def shrink (q : Nat) (i : Block) : Block := {i with pos := closeHole q 1 i.pos}

private theorem dropPin {q : Nat} {xs : List Nat} (s : Schedule u C) (pins : Pins s (q::xs)) :
    ∃ t : Schedule u (C-1), Pins t (xs.map (closeHole q 1)) := by
  obtain ⟨bounds, pairs, dis⟩ := pins
  simp only [List.forall_mem_cons] at bounds
  simp only [List.pairwise_cons] at pairs
  have apart {k i} (hi : s.has k i) : Sep i.pos (size u k) q 1 := dis hi q (by simp)
  have p {x} (mem : x ∈ xs) : Sep x 1 q 1 := Or.symm (pairs.1 x mem)
  let t : Schedule u (C-1) := {
    has := fun k j => ∃ i, s.has k i ∧ shrink q i = j
    valid := by
      rintro k _ ⟨i,h,rfl⟩
      change i.born ≤ i.last
      exact s.valid h
    bound := by
      rintro k _ ⟨i,h,rfl⟩
      have hc := s.bound h
      have a := apart h
      change closeHole q 1 i.pos + size u k ≤ C-1
      unfold closeHole
      unfold Sep at a
      split <;> omega
    separate := by
      rintro k l _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ diff a b
      have d : k ≠ l ∨ i ≠ j := diff.imp id (fun ne eq => ne (congrArg (shrink q) eq))
      exact (remove_resident bounds.1 (s.bound hi) (s.bound hj) (apart hi) (apart hj)
        (s.separate hi hj d a b)).2.2
    use := by
      rintro k _ l ⟨i,h,rfl⟩ mem
      obtain ⟨j,hj,reads⟩ := s.use l h mem
      exact ⟨_,⟨j,hj,rfl⟩,reads⟩
    sink := by
      obtain ⟨i,h⟩ := s.sink
      exact ⟨_,i,h,rfl⟩}
  refine ⟨t,?_,?_,?_⟩
  · intro y mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    have b := bounds.2 x m
    have e := p m
    unfold closeHole
    unfold Sep at e
    split <;> omega
  · rw [List.pairwise_map]
    exact pairs.2.imp_of_mem (fun {a b} ma mb s =>
      (remove_resident bounds.1 (bounds.2 a ma) (bounds.2 b mb) (p ma) (p mb) s).2.2)
  · rintro k _ ⟨i,hi,rfl⟩ y mem
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
    exact (remove_resident bounds.1 (s.bound hi) (bounds.2 x m) (apart hi) (p m)
      (dis hi x (List.mem_cons_of_mem _ m))).2.2

theorem manyPins (s : Schedule u C) (xs : List Nat) (pins : Pins s xs) : 5*u + xs.length ≤ C := by
  induction C generalizing xs with
  | zero =>
    cases xs with
    | nil => simpa using unlimited s
    | cons q _ => have := pins.1 q (by simp); omega
  | succ n ih =>
    cases xs with
    | nil => simpa using unlimited s
    | cons q xs =>
      obtain ⟨t,h⟩ := dropPin s pins
      have small := ih t (xs.map (closeHole q 1)) h
      simp only [List.length_map] at small
      simp only [List.length_cons]
      omega

inductive Route (core : Block → Prop) (t : Nat) : Block → Prop where
  | start {x} (inCore : core x) (paid : During x t) : Route core t x
  | step {x y} (prior : Route core t x) (inCore : core y) (read : Reads y x) : Route core t y

theorem span {core : Block → Prop} {g : Block} {t p : Nat} (r : Route core t g)
    (a : t ≤ p) (b : p ≤ g.last) : ∃ x, core x ∧ During x p := by
  induction r with
  | start hx ht => exact ⟨_,hx, Nat.le_trans ht.1 a, b⟩
  | @step x y _ hy read ih =>
    by_cases e : y.born ≤ p
    · exact ⟨y,hy,e,b⟩
    · exact ih (Nat.le_trans (Nat.le_of_not_ge e) read.2)

-- Each of the other r-1 routes already uses at least one page at p.
-- At p the target reads its H; from h to p that H is still live.
theorem early {core : Block → Prop} {t p h w r : Nat} {g z : Block}
    (route : Route core t g) (edge : Reads z g) (before : t ≤ h) (hold : h ≤ p)
    (tight : C < 5*u+r) (larger : u+1 ≤ w) (small : C < 3*u+3*w)
    (peak : ∀ x, core x → During x p → 4*u+w+(r-1) ≤ C)
    (wide : h ≤ z.born → z.born ≤ p → 3*u+3*w ≤ C) : z.born < h := by
  apply Nat.lt_of_not_ge
  intro after
  by_cases a : z.born ≤ p
  · exact (Nat.not_le_of_lt small) (wide after a)
  · obtain ⟨x,hx,live⟩ := span route (Nat.le_trans before hold) (Nat.le_trans (Nat.le_of_not_ge a) edge.2)
    have := peak x hx live
    omega

-- Above the mandatory disjoint baseline, x counts extra whole moves and y
-- their payload in pages (including any excess baseline width). A cheap log
-- leaves the target stationary and loses at most one terminal per extra move.
theorem eitherBudget {x y r d : Nat} (cut : C+d = 5*u+r)
    (charge : x ≤ y)
    (cheap : x = 0 ∨ y < u → ∃ s : Schedule u C, ∃ xs, Pins s xs ∧ r ≤ xs.length+x) :
    (1 ≤ x ∧ u ≤ y) ∨ (d ≤ x ∧ d ≤ y) := by
  have light (h : ∃ s : Schedule u C, ∃ xs, Pins s xs ∧ r ≤ xs.length+x) : d ≤ x := by
    obtain ⟨s,xs,pins,b⟩ := h
    have := manyPins s xs pins
    omega
  by_cases e : x = 0 ∨ y < u
  · have := light (cheap e); omega
  · omega

end Gap.Cut
#print axioms Gap.Cut.manyPins
#print axioms Gap.Cut.span
#print axioms Gap.Cut.early
#print axioms Gap.Cut.eitherBudget
