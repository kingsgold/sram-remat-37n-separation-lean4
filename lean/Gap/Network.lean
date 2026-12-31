import Gap.Batch

/- An arbitrary graph, not a list of independent schedules. A log entry
   names a whole logical tensor; counting the same name twice is allowed.
   We only need a necessary accounting rule, not exact matching of events. -/
namespace Gap.Network
open Unbounded Unbounded.Op Batch

structure Trace (C : Nat) where
  width : Nat → Nat
  edge : Nat → Nat → Prop
  has : Nat → Block → Prop
  valid : ∀ {k i}, has k i → i.born ≤ i.last
  use : ∀ {k i l}, has k i → edge k l → ∃ j, has l j ∧ Reads i j
  addr : Nat → Block → Nat → Nat
  bound : ∀ {k i t}, has k i → During i t → addr k i t + width k ≤ C
  separate : ∀ {k l i j t}, has k i → has l j → k ≠ l ∨ i ≠ j → During i t → During j t →
    Sep (addr k i t) (width k) (addr l j t) (width l)
  log : List Nat
  paid : ∀ {k i t}, has k i → During i t → During i (t+1) →
    addr k i t ≠ addr k i (t+1) → k ∈ log

variable {C : Nat} {s : Trace C}

structure Occurrence (s : Trace C) where
  u : Nat
  tag : Op → Nat
  inj : ∀ {k l}, tag k = tag l → k = l
  large : ∀ k, size u k ≤ s.width (tag k)
  edges : ∀ {k l}, l ∈ parents k → s.edge (tag k) (tag l)
  needed : ∃ i, s.has (tag G) i

def restrict (o : Occurrence s) : Movable o.u C where
  has k i := s.has (o.tag k) i
  valid h := s.valid h
  use l h mem := s.use h (o.edges mem)
  sink := o.needed
  addr k := s.addr (o.tag k)
  bound := by
    intro k i t h live
    exact Nat.le_trans (Nat.add_le_add_left (o.large k) _) (s.bound h live)
  separate := by
    intro k l i j t hi hj different ai aj
    have d : o.tag k ≠ o.tag l ∨ i ≠ j := different.imp (fun ne e => ne (o.inj e)) id
    have sep := s.separate hi hj d ai aj
    have a := o.large k
    have b := o.large l
    unfold Sep at *
    omega

theorem floor (o : Occurrence s) : 4*o.u ≤ C :=
  (movableSharp o.u C).mp ⟨restrict o⟩

theorem hit (o : Occurrence s) (tight : C < 5*o.u) : ∃ k, o.tag k ∈ s.log := by
  apply Classical.byContradiction
  intro none
  let empty : Run o.u C :=
    {m := restrict o
     log := []
     charged := by
       intro k i t h was now change
       exact False.elim (none ⟨k, s.paid h was now change⟩)}
  exact (Nat.not_le_of_lt tight) ((sharp o.u C).mp (zeroFreezes empty rfl))

structure Bid (s : Trace C) extends Occurrence s where
  tight : C < 5*u
  weight : Nat

def Bid.share (o : Bid s) (x : Nat) : Nat :=
  if x ∈ [o.tag H, o.tag A, o.tag P, o.tag B, o.tag D, o.tag E, o.tag F, o.tag G]
    then o.weight else 0

private theorem sumMono {α : Type} {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.forall_mem_cons] at h
    exact Nat.add_le_add h.1 (ih h.2)

private theorem entry {α : Type} {f : α → Nat} {x : α} {xs : List α} (h : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl | rest
    · omega
    · have := ih rest; omega

private theorem doubleSum {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons b bs ih => simp [← ih]
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons]
      omega

-- Ratios are handled by integer scaling of the per-name price. E.g. choose
-- price=1 for counts or price=width for payload. Overlap is charged explicitly.
theorem packing (bids : List (Bid s)) (price : Nat → Nat)
    (capacity : ∀ x ∈ s.log, (bids.map fun o => o.share x).sum ≤ price x) :
    (bids.map Bid.weight).sum ≤ (s.log.map price).sum := by
  have paid : ∀ o : Bid s, o.weight ≤ (s.log.map o.share).sum := by
    intro o
    obtain ⟨k,m⟩ := hit o.toOccurrence o.tight
    have h : o.share (o.tag k) = o.weight := by cases k <;> simp [Bid.share]
    exact Nat.le_trans (Nat.le_of_eq h.symm) (entry m)
  have each := sumMono (f := Bid.weight) (g := fun o => (s.log.map o.share).sum) bids (fun o _ => paid o)
  rw [doubleSum Bid.share bids s.log] at each
  exact Nat.le_trans each (sumMono s.log capacity)

-- A full copy needs both the old and new addresses simultaneously. An
-- overlap between motifs on an object too wide to copy costs no dual slack.
theorem fullCopyPacking (bids : List (Bid s)) (price : Nat → Nat)
    (copy : ∀ x ∈ s.log, ∃ a b, a+s.width x ≤ C ∧ b+s.width x ≤ C ∧ Sep a (s.width x) b (s.width x))
    (capacity : ∀ x, 2*s.width x ≤ C → (bids.map fun o => o.share x).sum ≤ price x) :
    (bids.map Bid.weight).sum ≤ (s.log.map price).sum := by
  apply packing
  intro x mem
  obtain ⟨a,b,ha,hb,sep⟩ := copy x mem
  apply capacity
  unfold Sep at sep
  omega

end Gap.Network
#print axioms Gap.Network.fullCopyPacking
#print axioms Gap.Network.floor
#print axioms Gap.Network.hit
#print axioms Gap.Network.packing
