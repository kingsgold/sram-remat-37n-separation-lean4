import Gap

/- Unbounded executions of the inner fork. Only the indicated reads are
   required; e.g. p may be made from nothing. We even allow several live
   copies of a logical name, provided their allocations are distinct. -/
namespace Gap.Unbounded

inductive Op where
  | H | A | P | B | D | E | F | G
  deriving DecidableEq
open Op

def size (u : Nat) : Op → Nat
  | H | G => 3*u
  | P | E => 2*u
  | _ => u

def parents : Op → List Op
  | A => [H]
  | B => [A, P]
  | D => [A]
  | E => [B, D]
  | F => [B, E]
  | G => [F]
  | _ => []

structure Schedule (u C : Nat) where
  has : Op → Block → Prop
  valid : ∀ {k i}, has k i → i.born ≤ i.last
  bound : ∀ {k i}, has k i → i.pos + size u k ≤ C
  separate : ∀ {k l i j}, has k i → has l j → k ≠ l ∨ i ≠ j → Conflict i (size u k) j (size u l)
  use : ∀ {k i} (l), has k i → l ∈ parents k → ∃ j, has l j ∧ Reads i j
  sink : ∃ i, has G i

private theorem pack3 {x y z w v t C : Nat}
    (xc : x+w ≤ C) (yc : y+v ≤ C) (zc : z+t ≤ C)
    (xy : Sep x w y v) (xz : Sep x w z t) (yz : Sep y v z t) : w+v+t ≤ C := by
  unfold Sep at *
  omega

private theorem pack4 {x y z q u C : Nat}
    (xc : x+2*u ≤ C) (yc : y+u ≤ C) (zc : z+u ≤ C) (qc : q+u ≤ C)
    (xy : Sep x (2*u) y u) (xz : Sep x (2*u) z u) (xq : Sep x (2*u) q u)
    (yz : Sep y u z u) (yq : Sep y u q u) (zq : Sep z u q u) : 5*u ≤ C := by
  unfold Sep at *
  omega

-- Working at the birth of a later A: its own H and A already occupy 4u.
-- Either the earlier A or its result carried into E is the fifth unit.
private theorem uniqueA {u C : Nat} (s : Schedule u C) (small : C < 5*u)
    {left right : Op} (ls : size u left = u) (lh : H ≠ left) (la : A ≠ left)
    {i j r t e : Block} (ai : s.has A i) (aj : s.has A j)
    (rr : s.has left r) (_tt : s.has right t) (_ee : s.has E e)
    (ri : Reads r i) (tj : Reads t j) (er : Reads e r) (et : Reads e t)
    (order : i.born ≤ j.born) : i = j := by
  obtain ⟨h, hh, jh⟩ := s.use H aj (by decide)
  have ac : j.pos + u ≤ C := s.bound aj
  have hc : h.pos + 3*u ≤ C := s.bound hh
  have ge := s.valid aj
  unfold Reads at *
  have hj : Sep h.pos (3*u) j.pos u := s.separate hh aj (.inl (by decide)) (by omega) (by omega)
  by_cases eq : i = j
  · exact eq
  exfalso
  by_cases overlap : j.born ≤ i.last
  · have hi : Sep h.pos (3*u) i.pos u := s.separate hh ai (.inl (by decide)) (by omega) (by omega)
    have ji : Sep j.pos u i.pos u := s.separate aj ai (.inr (Ne.symm eq)) (by omega) (by omega)
    have ic : i.pos + u ≤ C := s.bound ai
    have total := pack3 hc ac ic hj hi ji
    omega
  · have rc := s.bound rr
    have hr := s.separate hh rr (.inl lh) (by omega) (by omega)
    have jr := s.separate aj rr (.inl la) (by omega) (by omega)
    rw [ls] at rc hr jr
    have total := pack3 hc ac rc hj hr jr
    omega

-- If F reads a different B, it is either already live at E or must be
-- produced with a double-width P while E is still live.
private theorem uniqueB {u C : Nat} (s : Schedule u C) (small : C < 5*u)
    {b b' d e f : Block} (bb : s.has B b) (bb' : s.has B b') (dd : s.has D d)
    (ee : s.has E e) (_ff : s.has F f) (eb : Reads e b) (ed : Reads e d)
    (fb : Reads f b') (fe : Reads f e) : b = b' := by
  have ec : e.pos + 2*u ≤ C := s.bound ee
  have bc' : b'.pos + u ≤ C := s.bound bb'
  by_cases eq : b = b'
  · exact eq
  exfalso
  obtain ⟨p, pp, bp⟩ := s.use P bb' (by decide)
  unfold Reads at *
  have eb' : Sep e.pos (2*u) b'.pos u := s.separate ee bb' (.inl (by decide)) (by omega) (by omega)
  by_cases live : b'.born ≤ e.born
  · apply Nat.not_le_of_lt small
    exact pack4 ec (s.bound bb) (s.bound dd) bc'
      (s.separate ee bb (.inl (by decide)) (by omega) (by omega))
      (s.separate ee dd (.inl (by decide)) (by omega) (by omega)) eb'
      (s.separate bb dd (.inl (by decide)) (by omega) (by omega))
      (s.separate bb bb' (.inr eq) (by omega) (by omega))
      (s.separate dd bb' (.inl (by decide)) (by omega) (by omega))
  · have pc : p.pos + 2*u ≤ C := s.bound pp
    have total := pack3 ec pc bc'
      (s.separate ee pp (.inl (by decide)) (by omega) (by omega)) eb'
      (s.separate pp bb' (.inl (by decide)) (by omega) (by omega))
    omega

theorem unlimited {u C : Nat} (s : Schedule u C) : 5*u ≤ C := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨g, gg⟩ := s.sink
  obtain ⟨f, ff, gf⟩ := s.use F gg (by decide)
  obtain ⟨e, ee, fe⟩ := s.use E ff (by decide)
  obtain ⟨b', bb', fb⟩ := s.use B ff (by decide)
  obtain ⟨b, bb, eb⟩ := s.use B ee (by decide)
  obtain ⟨d, dd, ed⟩ := s.use D ee (by decide)
  have beq := uniqueB s small bb bb' dd ee ff eb ed fb fe
  subst b'
  obtain ⟨a, aa, ba⟩ := s.use A bb (by decide)
  obtain ⟨a', aa', da⟩ := s.use A dd (by decide)
  have aeq : a = a' := by
    rcases Nat.le_total a.born a'.born with l | r
    · exact uniqueA (left := B) s small rfl (by decide) (by decide) aa aa' bb dd ee ba da eb ed l
    · exact (uniqueA (left := D) s small rfl (by decide) (by decide) aa' aa dd bb ee da ba ed eb r).symm
  subst a'
  obtain ⟨h, hh, ah⟩ := s.use H aa (by decide)
  obtain ⟨p, pp, bp⟩ := s.use P bb (by decide)
  apply Nat.not_le_of_lt small
  apply Gap.lower (h := h.pos) (a := a.pos) (p := p.pos) (b := b.pos)
    (d := d.pos) (e := e.pos) (f := f.pos) (g := g.pos)
  have gc := s.valid gg
  unfold Reads at *
  refine ⟨s.bound hh, s.bound aa, s.bound pp, s.bound bb, s.bound dd, s.bound ee, s.bound ff, s.bound gg, ?_⟩
  exact ⟨s.separate hh aa (.inl (by decide)) (by omega) (by omega),
         s.separate aa pp (.inl (by decide)) (by omega) (by omega),
         s.separate aa bb (.inl (by decide)) (by omega) (by omega),
         s.separate pp bb (.inl (by decide)) (by omega) (by omega),
         s.separate aa dd (.inl (by decide)) (by omega) (by omega),
         s.separate bb dd (.inl (by decide)) (by omega) (by omega),
         s.separate bb ee (.inl (by decide)) (by omega) (by omega),
         s.separate dd ee (.inl (by decide)) (by omega) (by omega),
         s.separate bb ff (.inl (by decide)) (by omega) (by omega),
         s.separate ee ff (.inl (by decide)) (by omega) (by omega),
         s.separate ff gg (.inl (by decide)) (by omega) (by omega)⟩

-- Construct a non-vacuous schedule. The free P can even be made from A.
private def plan (u : Nat) : Op → Block
  | H => ⟨0,1,0⟩
  | A => ⟨1,4,3*u⟩
  | P => ⟨2,3,0⟩
  | B => ⟨3,6,2*u⟩
  | D => ⟨4,5,0⟩
  | E => ⟨5,6,3*u⟩
  | F => ⟨6,7,0⟩
  | G => ⟨7,7,u⟩

private theorem planApart (u : Nat) (k l : Op) (diff : k ≠ l) :
    Conflict (plan u k) (size u k) (plan u l) (size u l) := by
  cases k <;> cases l <;> simp [Conflict, Sep, plan, size] at * <;> omega

private theorem planReads (u : Nat) (k l : Op) (mem : l ∈ parents k) :
    Reads (plan u k) (plan u l) := by
  cases k <;> cases l <;> simp [parents, Reads, plan] at *

theorem sharp (u C : Nat) : Nonempty (Schedule u C) ↔ 5*u ≤ C := by
  constructor
  · rintro ⟨s⟩
    exact unlimited s
  · intro cap
    refine ⟨{ has := fun k i => i = plan u k
              valid := ?_, bound := ?_, separate := ?_, use := ?_
              sink := ⟨plan u G, rfl⟩ }⟩
    · intro k i eq
      subst i
      cases k <;> simp [plan]
    · intro k i eq
      subst i
      cases k <;> simp [plan, size] <;> omega
    · intro k l i j hi hj distinct
      subst i j
      apply planApart
      intro kl
      subst l
      exact distinct.elim (fun h => h rfl) (fun h => h rfl)
    · intro k i l hi mem
      subst i
      exact ⟨plan u l, rfl, planReads u k l mem⟩

/- Comparison model: the occupants may have a different contiguous
   address at each run. No storage is charged here for moving them. -/
def During (i : Block) (t : Nat) : Prop := i.born ≤ t ∧ t ≤ i.last

structure Movable (u C : Nat) where
  has : Op → Block → Prop
  valid : ∀ {k i}, has k i → i.born ≤ i.last
  use : ∀ {k i} (l), has k i → l ∈ parents k → ∃ j, has l j ∧ Reads i j
  sink : ∃ i, has G i
  addr : Op → Block → Nat → Nat
  bound : ∀ {k i t}, has k i → During i t → addr k i t + size u k ≤ C
  separate : ∀ {k l i j t}, has k i → has l j → k ≠ l ∨ i ≠ j → During i t → During j t →
    Sep (addr k i t) (size u k) (addr l j t) (size u l)

-- Only B changes its address, between runs 4 and 5. E starts at 2u, not 3u.
def shifted (u : Nat) (k : Op) (t : Nat) : Nat :=
  match k with
  | B => if t ≤ 4 then 2*u else u
  | E => 2*u
  | _ => (plan u k).pos

private theorem moveApart (u t : Nat) (k l : Op) (diff : k ≠ l)
    (a : During (plan u k) t) (b : During (plan u l) t) :
    Sep (shifted u k t) (size u k) (shifted u l t) (size u l) := by
  by_cases before : t ≤ 4 <;> cases k <;> cases l <;>
    simp [During, shifted, plan, size, Sep, before] at diff a b ⊢ <;> omega

theorem movableSharp (u C : Nat) : Nonempty (Movable u C) ↔ 4*u ≤ C := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨g, gg⟩ := s.sink
    obtain ⟨f, ff, gf⟩ := s.use F gg (by decide)
    have dt : During g g.born := ⟨Nat.le_refl _, s.valid gg⟩
    have ft : During f g.born := ⟨Nat.le_of_lt gf.1, gf.2⟩
    have gc : s.addr G g g.born + 3*u ≤ C := s.bound gg dt
    have fc : s.addr F f g.born + u ≤ C := s.bound ff ft
    have dis : Sep (s.addr G g g.born) (3*u) (s.addr F f g.born) u :=
      s.separate gg ff (.inl (by decide)) dt ft
    unfold Sep at dis
    omega
  · intro cap
    refine ⟨{ has := fun k i => i = plan u k
              valid := ?_, use := ?_, sink := ⟨plan u G, rfl⟩
              addr := fun k _ t => shifted u k t
              bound := ?_, separate := ?_ }⟩
    · intro k i eq
      subst i
      cases k <;> simp [plan]
    · intro k i l hi mem
      subst i
      exact ⟨plan u l, rfl, planReads u k l mem⟩
    · intro k i t _ _
      by_cases before : t ≤ 4 <;> cases k <;> simp [size, shifted, plan, before] <;> omega
    · intro k l i j t hi hj distinct ai aj
      subst i j
      refine moveApart u t k l ?_ ai aj
      intro kl
      subst l
      exact distinct.elim (fun h => h rfl) (fun h => h rfl)

theorem separation (u C : Nat) :
    (Nonempty (Movable u C) ∧ ¬ Nonempty (Schedule u C)) ↔ 4*u ≤ C ∧ C < 5*u := by
  rw [movableSharp, sharp]
  omega

end Gap.Unbounded
#print axioms Gap.Unbounded.movableSharp
#print axioms Gap.Unbounded.separation
#print axioms Gap.Unbounded.unlimited
#print axioms Gap.Unbounded.sharp
