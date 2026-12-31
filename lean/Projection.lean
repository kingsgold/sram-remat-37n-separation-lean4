import Diamond

namespace Diamond
open Gap Gap.Unbounded Gap.Unbounded.Op Node Class
variable {C : Nat} {s : Exec C} {j : Stage} {lo hi : Nat}

-- An empty incoming boundary. Every core value read in the window was
-- made inside it. No such premise is needed at time zero.
def Fresh (s : Exec C) (j : Stage) (lo : Nat) : Prop :=
  ∀ {k b}, s.has (core j k) b → b.born < lo → b.last < lo

theorem initial (s : Exec C) (j : Stage) : Fresh s j 0 := by
  intro k b _ lt
  omega

structure Kept (s : Exec C) (j : Stage) (lo hi : Nat) (k : Op) (b : Block) : Prop where
  has : s.has (core j k) b
  first : lo ≤ b.born
  last : b.born ≤ hi
  used : k = H → ∃ a, PairAt s j hi b a

theorem Kept.anchor {k : Op} {b : Block} (keep : Kept s j lo hi k b) :
    ∃ h a, PairAt s j hi h a ∧ h.born ≤ b.born := by
  by_cases e : k = H
  · obtain ⟨a,p⟩ := keep.used e
    exact ⟨b,a,p,Nat.le_refl _⟩
  · obtain ⟨h,a,p⟩ := anchored keep.has e
    exact ⟨h,a,⟨p.hh,p.aa,p.edge,Nat.le_trans p.cut keep.last⟩,
      Nat.le_trans (Nat.le_of_lt p.edge.1) p.cut⟩

theorem closed {k l : Op} {b : Block} (fresh : Fresh s j lo)
    (hb : Kept s j lo hi k b) (dep : l ∈ parents k) :
    ∃ v, Kept s j lo hi l v ∧ Reads b v := by
  obtain ⟨v,hv,read⟩ := parent hb.has dep
  have lower : lo ≤ v.born := by
    apply Nat.le_of_not_gt
    intro lt
    exact (Nat.not_le_of_lt (fresh hv lt)) (Nat.le_trans hb.first read.2)
  refine ⟨v,⟨hv,lower,Nat.le_trans (Nat.le_of_lt read.1) hb.last,?_⟩,read⟩
  intro e
  subst l
  have eq : k = A := by cases k <;> simp [parents] at dep ⊢
  subst k
  exact ⟨b,hv,hb.has,read,hb.last⟩

def clip (s : Exec C) (j : Stage) (hi : Nat) (k : Op) (b : Block) : Block :=
  ⟨b.born,min b.last hi,base s (core j k) b⟩

-- Build an actual immutable-address schedule by clipping lifetimes to
-- the window; give it only edges justified by physical reads in the DAG.
def project (fresh : Fresh s j lo) (silent : Silent s (grp j) lo hi)
    (goal : ∃ g, s.has (core j G) g ∧ lo ≤ g.born ∧ g.born ≤ hi) : Schedule (unit j) C where
  has k b := ∃ i, Kept s j lo hi k i ∧ clip s j hi k i = b
  valid := by
    rintro k _ ⟨i,h,rfl⟩
    exact Nat.le_min.mpr ⟨s.valid h.has,h.last⟩
  bound := by
    rintro k _ ⟨i,h,rfl⟩
    change s.addr (core j k) i i.born + width (core j k) ≤ C
    exact s.bound h.has ⟨Nat.le_refl _,s.valid h.has⟩
  separate := by
    rintro k l _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ diff ab ba
    have ne : core j k ≠ core j l ∨ a ≠ b := by
      by_cases e : k = l
      · subst l
        exact .inr (fun eq => by subst b; simp at diff)
      · exact .inl (by simp [e])
    let t := max a.born b.born
    have ah := ha.last
    have bh := hb.last
    have av := s.valid ha.has
    have bv := s.valid hb.has
    simp only [clip] at ab ba
    have liveA : During a t := by unfold During t; omega
    have liveB : During b t := by unfold During t; omega
    have limit : t ≤ hi := by unfold t; omega
    have sep := s.sep ha.has hb.has ne liveA liveB
    rw [steady silent ha.has ha.first liveA limit,steady silent hb.has hb.first liveB limit] at sep
    exact sep
  use := by
    rintro k _ l ⟨a,h,rfl⟩ mem
    obtain ⟨b,hb,edge⟩ := closed fresh h mem
    exact ⟨_,⟨b,hb,rfl⟩,edge.1,Nat.le_min.mpr ⟨edge.2,h.last⟩⟩
  sink := by
    obtain ⟨g,hg,first,last⟩ := goal
    exact ⟨_,g,⟨hg,first,last,by simp⟩,rfl⟩

-- No quota or assumption about which version was used by the sink.
theorem windowHit {g : Block} (tight : C < 5*unit j) (fresh : Fresh s j lo)
    (hg : s.has (core j G) g) (after : lo ≤ g.born) :
    ∃ e ∈ s.log, cls e.node = grp j ∧ lo ≤ e.tick ∧ e.tick < g.born := by
  apply Classical.byContradiction
  intro no
  have silent : Silent s (grp j) lo g.born := fun e m eq a b => no ⟨e,m,eq,a,b⟩
  have low := unlimited (project fresh silent ⟨g,hg,after,Nat.le_refl _⟩)
  omega

end Diamond
#print axioms Diamond.Kept.anchor
#print axioms Diamond.closed
#print axioms Diamond.windowHit
