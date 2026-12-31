import Residue

namespace Scatter
open Diamond Diamond.Stage

-- Count different residues, not marks with multiplicity. Erasing one
-- matched occurrence avoids relying on a finite-set library.
theorem chargeMany (xs ys : List Nat) (unique : xs.Nodup) (all : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at unique
    simp only [List.forall_mem_cons] at all
    have rest : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x m
      have ne : x ≠ a := fun e => unique.1 (e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (all.2 x m)
    have l := ih (ys.erase a) unique.2 rest
    rw [List.length_erase_of_mem all.1] at l
    have p := List.length_pos_of_mem all.1
    simp only [List.length_cons]
    omega

theorem billed (xs : List Copy) :
    (marked xs s0).length + (marked xs s1).length + (marked xs s2).length + (marked xs s3).length ≤
      volume xs := by
  induction xs with
  | nil => simp [marked,volume]
  | cons e es ih =>
    have step (j : Stage) : (marked (e::es) j).length =
        (if owner e.name = some j then e.len else 0) + (marked es j).length := by
      by_cases h : owner e.name = some j <;> simp [marked,h]
    rw [step,step,step,step]
    have plus : volume (e::es) = e.len + volume es := by simp [volume]
    rw [plus]
    cases who : owner e.name with
    | none => simp; omega
    | some j => cases j <;> simp <;> omega

theorem indices (a n : Nat) : (List.range' a n).Nodup := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range',List.nodup_cons]
    exact ⟨by simp [List.mem_range']; intro x _; omega,ih _⟩

variable {N B M T : Nat}

def debt (B : Nat) (i : Stage) := stride i - ((B-64)-4*stride i)

theorem columnDebt (s : Run N B) {j : Nat} (hj : j < N) (i : Stage) :
    debt B i ≤ (marked (s.log j) i).length := by
  let first := (B-64)-4*stride i
  let xs := List.range' first (stride i-first)
  have all : ∀ r ∈ xs, r ∈ marked (s.log j) i := by
    intro r mr
    simp [xs,List.mem_range'] at mr
    unfold first at mr
    exact mustTouch s hj (by omega) (by omega)
  have b := chargeMany xs _ (indices _ _) all
  simpa [xs,first,debt] using b

-- Simultaneous lower bound in bytes from four different core widths.
theorem perStage (s : Run N B) {j : Nat} (hj : j < N) (room : 6208 ≤ B) :
    (7744-B)+(7424-B)+(7104-B)+(6784-B) ≤ volume (s.log j) := by
  have d := Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (columnDebt s hj s0) (columnDebt s hj s1)) (columnDebt s hj s2)) (columnDebt s hj s3)) (billed _)
  simp only [debt,stride,unit] at d
  omega

theorem accumulate {log : Nat → List Copy} {price : List Copy → Nat} {d : Nat}
    (h : ∀ j < N, d ≤ price (log j)) : N*d ≤ total log price N := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add (ih fun j l => h j (by omega)) (h n (by omega))

theorem lower (h : Feasible N B M T) (room : 6208 ≤ B) (tight : B < 7744) :
    N ≤ M ∧ N*((7744-B)+(7424-B)+(7104-B)+(6784-B)) ≤ T := by
  obtain ⟨s,m,t⟩ := h
  have p : ∀ j < N, 1 ≤ (s.log j).length := by
    intro j l
    have d := perStage s l room
    cases e : s.log j with
    | nil => rw [e] at d; simp [volume] at d; omega
    | cons => simp
  have n := accumulate (log := s.log) (price := List.length) p
  rw [Nat.mul_one] at n
  exact ⟨Nat.le_trans n m, Nat.le_trans (accumulate (log := s.log) (price := volume)
    (fun _ l => perStage s l room)) t⟩

end Scatter
#print axioms Scatter.chargeMany
#print axioms Scatter.billed
#print axioms Scatter.indices
#print axioms Scatter.accumulate
#print axioms Scatter.columnDebt
#print axioms Scatter.perStage
#print axioms Scatter.lower
