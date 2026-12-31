import Exact

namespace Diamond
open Gap Gap.Unbounded Node

-- Stronger relaxation: integer byte addresses with no alignment at all.
-- The constant input permanently occupies [0,64). A relocation is charged
-- in full even if it shifts by a single byte. Scratch is zero on this DAG.
structure Arena (B : Nat) where
  has : Node → Block → Prop
  valid : ∀ {k i}, has k i → i.born ≤ i.last
  use : ∀ {k i l}, has k i → l ∈ deps k → ∃ j, has l j ∧ Reads i j
  sink : ∃ o, has out o
  addr : Node → Block → Nat → Nat
  fit : ∀ {k i t}, has k i → During i t → 64 ≤ addr k i t ∧ addr k i t + 64*width k ≤ B
  separate : ∀ {k l i j t}, has k i → has l j → k ≠ l ∨ i ≠ j → During i t → During j t →
    Gap.Sep (addr k i t) (64*width k) (addr l j t) (64*width l)
  log : List Move
  paid : ∀ {k i t}, has k i → During i t → During i (t+1) → addr k i t ≠ addr k i (t+1) →
    ∃ e ∈ log, e.node = k ∧ e.tick = t

variable {B M T : Nat}

def integerBudget (B M T : Nat) : Prop :=
  ∃ s : Arena B, s.log.length ≤ M ∧ 64*payload s.log ≤ T

-- Flooring is monotone on the ordered line. It never introduces a new
-- change of address. Do not round up the budget or round down the widths.
def normalize (s : Arena B) : Exec (B / 64 - 1) where
  has := s.has
  valid := s.valid
  use := s.use
  sink := s.sink
  addr k i t := s.addr k i t / 64 - 1
  bound := by
    intro k i t h live
    have f := s.fit h live
    omega
  sep := by
    intro k l i j t hi hj ne a b
    have f := s.fit hi a
    have g := s.fit hj b
    have dis := s.separate hi hj ne a b
    unfold Gap.Sep at *
    omega
  log := s.log
  paid := by
    intro k i t h a b ne
    apply s.paid h a b
    exact fun eq => ne (congrArg (fun x => x / 64 - 1) eq)

def expand (s : Exec (B / 64 - 1)) : Arena B where
  has := s.has
  valid := s.valid
  use := s.use
  sink := s.sink
  addr k i t := 64 + 64*s.addr k i t
  fit := by
    intro k i t h live
    have room := floor s
    have f := s.bound h live
    omega
  separate := by
    intro k l i j t hi hj ne a b
    have dis := s.sep hi hj ne a b
    unfold Gap.Sep at *
    omega
  log := s.log
  paid := by
    intro k i t h a b ne
    apply s.paid h a b
    exact fun eq => ne (congrArg (fun x => 64+64*x) eq)

theorem unaligned (B M T : Nat) : integerBudget B M T ↔ SRAM B M T := by
  constructor
  · rintro ⟨s,m,t⟩
    exact ⟨normalize s,m,t⟩
  · rintro ⟨s,m,t⟩
    exact ⟨expand (B := B) s,m,t⟩

theorem exactBytes (B M T : Nat) : integerBudget B M T ↔ Diamond.Fits (B / 64 - 1) M T :=
  (unaligned B M T).trans (exactLoose _ _ _)

theorem sandwich (B M T : Nat) : integerBudget B M T ↔ SerialBudget (B / 64 - 1) M T :=
  (exactBytes B M T).trans (exactSerial _ _ _).symm

theorem mixedIntervals (B M T : Nat) (low : 6784 ≤ B) (high : B < 6912) :
    integerBudget B M T ↔ (4 ≤ M ∧ 5760 ≤ T) ∨
      (if B < 6848 then 6 ≤ M ∧ 4608 ≤ T else 5 ≤ M ∧ 4544 ≤ T) := by
  rw [unaligned]
  split
  · have eq : B / 64 - 1 = 6784 / 64 - 1 := by omega
    unfold SRAM
    rw [eq]
    exact bytes6784 M T
  · have eq : B / 64 - 1 = 6848 / 64 - 1 := by omega
    unfold SRAM
    rw [eq]
    exact bytes6848 M T

end Diamond
#print axioms Diamond.unaligned
#print axioms Diamond.exactBytes
#print axioms Diamond.sandwich
#print axioms Diamond.mixedIntervals
