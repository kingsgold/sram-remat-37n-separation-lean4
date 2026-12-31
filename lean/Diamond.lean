import Gap.Cut

/- Each unit is a page in the suffix after the pinned input. A Block is a
   version ID including its birth and last live run. Its pos field may be
   used as a serial number. Only addr gives the actual page at a run. -/
namespace Diamond
open Gap Gap.Unbounded Gap.Unbounded.Op

inductive Stage where
  | s0 | s1 | s2 | s3
  deriving DecidableEq
open Stage

inductive Node where
  | core (j : Stage) (k : Op)
  | tip (j : Stage)
  | out
  deriving DecidableEq
open Node

def unit : Stage → Nat
  | s0 => 24 | s1 => 23 | s2 => 22 | s3 => 21

def width : Node → Nat
  | core j k => size (unit j) k
  | _ => 1

def extra : Stage → Op → List Node
  | j, P => [core j A]
  | s1, H | s2, H => [tip s0]
  | s3, H => [tip s1,tip s2]
  | _, _ => []

def deps : Node → List Node
  | core j k => (parents k).map (core j) ++ extra j k
  | tip j => [core j G]
  | out => [tip s0,tip s1,tip s2,tip s3]

inductive Class where
  | grp (j : Stage) | leaf (j : Stage) | final
  deriving DecidableEq
open Class

def cls : Node → Class
  | core j _ => grp j
  | tip j => leaf j
  | out => final

structure Move where
  node : Node
  tick : Nat

-- Overcharging is allowed. A log entry is specific to a name and gap
-- between consecutive runs. No uniqueness, work budget or run limit.
structure Exec (C : Nat) where
  has : Node → Block → Prop
  valid : ∀ {k i}, has k i → i.born ≤ i.last
  use : ∀ {k i l}, has k i → l ∈ deps k → ∃ j, has l j ∧ Reads i j
  sink : ∃ o, has out o
  addr : Node → Block → Nat → Nat
  bound : ∀ {k i t}, has k i → During i t → addr k i t + width k ≤ C
  sep : ∀ {k l i j t}, has k i → has l j → k ≠ l ∨ i ≠ j → During i t → During j t →
    Sep (addr k i t) (width k) (addr l j t) (width l)
  log : List Move
  paid : ∀ {k i t}, has k i → During i t → During i (t+1) → addr k i t ≠ addr k i (t+1) →
    ∃ e ∈ log, e.node = k ∧ e.tick = t

variable {C : Nat} {s : Exec C} {j : Stage} {k : Op} {i : Block}

def Silent (s : Exec C) (cl : Class) (lo hi : Nat) : Prop :=
  ∀ e ∈ s.log, cls e.node = cl → lo ≤ e.tick → e.tick < hi → False

abbrev base (s : Exec C) (n : Node) (i : Block) := s.addr n i i.born

theorem steady {n : Node} {lo hi t : Nat} (quiet : Silent s (cls n) lo hi)
    (h : s.has n i) (after : lo ≤ i.born) (live : During i t) (cut : t ≤ hi) :
    s.addr n i t = base s n i := by
  induction t with
  | zero =>
    have b : i.born = 0 := Nat.eq_zero_of_le_zero live.1
    unfold base
    rw [b]
  | succ t ih =>
    by_cases b : i.born = t+1
    · unfold base; rw [b]
    have prev : During i t := by unfold During at *; omega
    apply Eq.trans _ (ih prev (by omega))
    apply Eq.symm
    apply Classical.byContradiction
    intro d
    obtain ⟨e,m,key,tick⟩ := s.paid h prev live d
    exact quiet e m (by rw [key]) (by unfold During at prev; omega) (by omega)

theorem parent {l : Op} (h : s.has (core j k) i) (mem : l ∈ parents k) :
    ∃ a, s.has (core j l) a ∧ Reads i a := by
  apply s.use h
  exact List.mem_append_left _ (List.mem_map.mpr ⟨l,mem,rfl⟩)

theorem tipRead (h : s.has (tip j) i) : ∃ g, s.has (core j G) g ∧ Reads i g :=
  s.use h (by simp [deps])

theorem finalRead (h : s.has out i) (j : Stage) : ∃ z, s.has (tip j) z ∧ Reads i z :=
  s.use h (by cases j <;> simp [deps])

structure PairAt (s : Exec C) (j : Stage) (stop : Nat) (h a : Block) : Prop where
  hh : s.has (core j H) h
  aa : s.has (core j A) a
  edge : Reads a h
  cut : a.born ≤ stop

-- Every non-H run descends from an A, even P. This extra edge is not
-- required by the older core, but matters when projecting fixed pages.
theorem anchored (hi : s.has (core j k) i) (nk : k ≠ H) :
    ∃ h a, PairAt s j i.born h a := by
  suffices ∀ t k (b : Block), b.born = t → s.has (core j k) b → k ≠ H →
      ∃ h a, PairAt s j t h a from this i.born k i rfl hi nk
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro op b tb hb nonH
    by_cases isA : op = A
    · subst op
      obtain ⟨h,hh,edge⟩ := parent (l := H) hb (by decide)
      exact ⟨h,b,hh,hb,edge,Nat.le_of_eq tb⟩
    have ex : ∃ p, p ≠ H ∧ core j p ∈ deps (core j op) := by
      cases op with
      | H | A => contradiction
      | P => exact ⟨A, by decide, by simp [deps,extra]⟩
      | B | D => exact ⟨A, by decide, by simp [deps,parents]⟩
      | E | F => exact ⟨B, by decide, by simp [deps,parents]⟩
      | G => exact ⟨F, by decide, by simp [deps,parents]⟩
    obtain ⟨p,np,mem⟩ := ex
    obtain ⟨v,hv,read⟩ := s.use hb mem
    have lt : v.born < t := tb ▸ read.1
    obtain ⟨h,a,pair⟩ := ih v.born lt p v rfl hv np
    exact ⟨h,a,pair.hh,pair.aa,pair.edge,Nat.le_trans pair.cut (Nat.le_of_lt lt)⟩

theorem coreRequired (s : Exec C) (j : Stage) : ∃ g, s.has (core j G) g := by
  obtain ⟨o,ho⟩ := s.sink
  obtain ⟨z,hz,_⟩ := finalRead ho j
  obtain ⟨g,hg,_⟩ := tipRead hz
  exact ⟨g,hg⟩

theorem floor (s : Exec C) : 96 ≤ C := by
  obtain ⟨g,hg⟩ := coreRequired s s0
  obtain ⟨f,hf,read⟩ := parent (l := F) hg (by decide)
  have a : During g g.born := ⟨Nat.le_refl _,s.valid hg⟩
  have b : During f g.born := ⟨Nat.le_of_lt read.1,read.2⟩
  have sep := s.sep hg hf (.inl (by decide)) a b
  have bound := s.bound hg a
  have bound' := s.bound hf b
  simp only [Gap.Sep,width,size,unit] at sep bound bound'
  omega

end Diamond
#print axioms Diamond.steady
#print axioms Diamond.anchored
#print axioms Diamond.coreRequired
#print axioms Diamond.floor
