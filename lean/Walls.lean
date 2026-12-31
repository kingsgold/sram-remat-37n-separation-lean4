import Carry

namespace Diamond
open Gap Gap.Unbounded Gap.Unbounded.Op Gap.Cut Stage Node Class
variable {C : Nat} {s : Exec C} {i j : Stage} {o x y z : Block}

abbrev wall (s : Exec C) (j : Stage) (o z : Block) := s.addr (tip j) z o.born

def Safe (s : Exec C) (i : Stage) (o : Block) (x : Nat) : Prop :=
  x+1 ≤ C ∧ ∀ {k b}, Kept s i 0 o.born k b → Gap.Sep (base s (core i k) b) (size (unit i) k) x 1

def Bank (s : Exec C) (i : Stage) (o : Block) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, Safe s i o x) ∧ xs.Pairwise (fun x y => Gap.Sep x 1 y 1)

theorem Terminal.atEnd (q : Terminal s j o z) : During z o.born :=
  ⟨Nat.le_of_lt q.final.1,q.final.2⟩

theorem disjointWalls (p : Terminal s i o x) (q : Terminal s j o y) (ne : i ≠ j) :
    Gap.Sep (wall s i o x) 1 (wall s j o y) 1 :=
  s.sep p.hz q.hz (.inl (by simp [ne])) p.atEnd q.atEnd

-- Every retained version has a real H/A ancestor (or is such an H).
-- A terminal that stays at the same address must avoid it at birth.
theorem fixedWall (q : Terminal s j o z)
    (early : ∀ {h a}, PairAt s i o.born h a → z.born < h.born)
    (zero : tips s.log j = 0) : Safe s i o (wall s j o z) := by
  refine ⟨s.bound q.hz q.atEnd,?_⟩
  intro k b kept
  obtain ⟨h,a,p,prior⟩ := kept.anchor
  have live : During z b.born :=
    ⟨Nat.le_trans (Nat.le_of_lt (early p)) prior,Nat.le_trans kept.last q.final.2⟩
  have born : During b b.born := ⟨Nat.le_refl _,s.valid kept.has⟩
  have sep := s.sep kept.has q.hz (.inl (by simp)) born live
  have silent := quiet (s := s) zero 0 o.born
  have eq := steady silent q.hz (Nat.zero_le _) live kept.last
  have last := steady silent q.hz (Nat.zero_le _) q.atEnd (Nat.le_refl _)
  rw [eq,←last] at sep
  exact sep

theorem bankBound (goal : Terminal s i o z) (zero : count s.log i = 0)
    {xs : List Nat} (walls : Bank s i o xs) : 5*unit i + xs.length ≤ C := by
  obtain ⟨g,hg,r⟩ := tipRead goal.hz
  have endg := Nat.le_of_lt (Nat.lt_trans r.1 goal.final.1)
  let a := project (initial s i) (quiet zero 0 o.born) ⟨g,hg,Nat.zero_le _,endg⟩
  apply manyPins a xs
  refine ⟨fun x m => (walls.1 x m).1,walls.2,?_⟩
  rintro k _ ⟨b,hb,rfl⟩ x m
  exact (walls.1 x m).2 hb

private def add (n p : Nat) (xs : List Nat) : List Nat := if n=0 then p::xs else xs

private theorem addBank {xs : List Nat} {n p : Nat} (prev : Bank s i o xs)
    (ok : n = 0 → Safe s i o p) (dis : ∀ x ∈ xs, Gap.Sep p 1 x 1) : Bank s i o (add n p xs) := by
  unfold add
  split
  · rename_i he
    exact ⟨List.forall_mem_cons.mpr ⟨ok he,prev.1⟩,List.pairwise_cons.mpr ⟨dis,prev.2⟩⟩
  · exact prev

private theorem addLength (n p : Nat) (xs : List Nat) : xs.length + 1 ≤ (add n p xs).length + n := by
  unfold add
  split <;> simp <;> omega

private theorem addDis {x y n : Nat} {xs : List Nat} (first : Gap.Sep x 1 y 1)
    (tail : ∀ p ∈ xs, Gap.Sep x 1 p 1) : ∀ p ∈ add n y xs, Gap.Sep x 1 p 1 := by
  unfold add
  split
  · exact List.forall_mem_cons.mpr ⟨first,tail⟩
  · exact tail

-- The mandatory earlier charges are used only once. A different charged
-- terminal can release at most one pin, regardless of how often it moves.
theorem forkCut (s : Exec C) (i : Stage) (arm : i = s1 ∨ i = s2)
    (one : count s.log s0 = 1) (zero : count s.log i = 0) :
    5*unit i+1 ≤ C + tips s.log s0 := by
  by_cases short : C < 5*unit i+1
  · obtain ⟨o,ho⟩ := s.sink
    obtain ⟨g,goal⟩ := terminal ho i
    obtain ⟨z,q⟩ := terminal ho s0
    have early {h a} (p : PairAt s i o.born h a) := forkEarly p q arm short one
    have w := fixedWall q early
    have empty : Bank s i o [] := by simp [Bank]
    have pins := addBank empty w (by simp)
    have b := bankBound goal zero pins
    have l := addLength (tips s.log s0) (wall s s0 o z) []
    simp only [List.length_nil] at l
    omega
  · omega

theorem joinCut (s : Exec C) (n0 : count s.log s0 = 1) (n1 : count s.log s1 = 1)
    (n2 : count s.log s2 = 1) (n3 : count s.log s3 = 0) :
    108 ≤ C + tips s.log s0 + tips s.log s1 + tips s.log s2 := by
  by_cases small : C < 108
  · obtain ⟨o,ho⟩ := s.sink
    obtain ⟨g,goal⟩ := terminal ho s3
    obtain ⟨x,u⟩ := terminal ho s0
    obtain ⟨y,v⟩ := terminal ho s1
    obtain ⟨z,w⟩ := terminal ho s2
    have early {h a} (p : PairAt s s3 o.born h a) := joinEarly p u v w small n0 n1 n2
    have ux := fixedWall (i := s3) u (fun p => (early p).1)
    have vy := fixedWall (i := s3) v (fun p => (early p).2.1)
    have wz := fixedWall (i := s3) w (fun p => (early p).2.2)
    have xy := disjointWalls u v (by decide)
    have yz := disjointWalls v w (by decide)
    have xz := disjointWalls u w (by decide)
    have empty : Bank s s3 o [] := by simp [Bank]
    have one := addBank empty wz (by simp)
    have two := addBank one vy (addDis yz (by simp))
    have three := addBank two ux (addDis xy (addDis xz (by simp)))
    have b := bankBound goal n3 three
    simp only [unit] at b
    let l := add (tips s.log s2) (wall s s2 o z) []
    have a1 := addLength (tips s.log s2) (wall s s2 o z) []
    have a2 := addLength (tips s.log s1) (wall s s1 o y) l
    have a3 := addLength (tips s.log s0) (wall s s0 o x) (add (tips s.log s1) (wall s s1 o y) l)
    simp only [List.length_nil] at a1
    unfold l at a2 a3
    omega
  · omega

end Diamond
#print axioms Diamond.fixedWall
#print axioms Diamond.bankBound
#print axioms Diamond.forkCut
#print axioms Diamond.joinCut
