import Rotate

namespace Scatter
open Gap Gap.Unbounded Diamond

-- The old Good evidence is used only for the graph and the clock.
-- All physical addresses, including transient destinations, are rechecked.
structure Scene (B : Nat) where
  rows : List Row
  plan : Layout
  cap : Line
  d : Nat
  hd : d ≤ 255
  enough : cap.val d ≤ B-64
  timing : River.Good 7744 rows
  tested : Scatter.accepted cap plan rows = true

namespace Scene
variable {B : Nat} (s : Scene B) {j k t : Nat} {r q : Row}

theorem space (mr : r ∈ s.rows) : Room s.plan r s.d (B-64) := by
  have ok := s.tested
  simp only [Scatter.accepted,Bool.and_eq_true,List.all_eq_true] at ok
  exact room s.hd s.enough (ok.1 r mr)

private theorem boundary {x y : Line} (mr : r ∈ s.rows) (mq : q ∈ s.rows) (lt : j < k)
    (a : During (River.placed j r) t) (b : During (River.placed k q) t)
    (u : View s.plan r (t-80*j) x) (v : View s.plan q (t-80*k) y) :
    x.val s.d+len r ≤ y.val s.d := by
  have last := (River.ports s.timing.1 mr).2.2.2.1
  simp only [During,River.placed] at a b
  have before := (s.space mr).late (by omega)
  have after := (s.space mq).early (by omega)
  have dx := (viewRange (s.space mr) u).2
  have dy := (viewRange (s.space mq) v).1
  omega

-- At a copy tick, either member of a source/destination pair may be
-- chosen as a View. In particular this proves the destination is free.
theorem transient {x y : Line} (mr : r ∈ s.rows) (mq : q ∈ s.rows) (diff : j ≠ k ∨ r ≠ q)
    (a : During (River.placed j r) t) (b : During (River.placed k q) t)
    (u : View s.plan r (t-80*j) x) (v : View s.plan q (t-80*k) y) :
    Gap.Sep (x.val s.d) (len r) (y.val s.d) (len q) := by
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact .inl (s.boundary mr mq lt a b u v)
  · subst k
    have ok := s.tested
    simp only [Scatter.accepted,Bool.and_eq_true] at ok
    exact bothViews s.hd ok.2 mr mq (diff.resolve_left (fun h => h rfl))
      (River.onClock a) (River.onClock b) u v
  · exact .inr (s.boundary mq mr gt b a v u)

theorem occupied {a b : Nat} (mr : r ∈ s.rows) (mq : q ∈ s.rows)
    (diff : j ≠ k ∨ r ≠ q ∨ a ≠ b)
    (lr : During (River.placed j r) t) (lq : During (River.placed k q) t)
    (ia : a < len r) (ib : b < len q) :
    locate s.plan r s.d j t a ≠ locate s.plan q s.d k t b := by
  by_cases different : j ≠ k ∨ r ≠ q
  · obtain ⟨x,u,ux,vx⟩ := belongs (s.space mr) lr ia
    obtain ⟨y,v,uy,vy⟩ := belongs (s.space mq) lq ib
    have dis := s.transient mr mq different lr lq u v
    unfold Gap.Sep at dis
    omega
  · have eq : j=k := Classical.byContradiction (fun h => different (.inl h))
    have er : r=q := Classical.byContradiction (fun h => different (.inr h))
    subst k q
    have ne : a ≠ b := by simpa using diff
    exact injective (s.space mr) ia ib ne j t

theorem fit {a : Nat} (mr : r ∈ s.rows) (live : During (River.placed j r) t) (ia : a < len r) :
    locate s.plan r s.d j t a < B-64 := by
  obtain ⟨x,v,_,hi⟩ := belongs (s.space mr) live ia
  have le := (viewRange (s.space mr) v).2
  have cap := (s.space mr).fit
  omega

end Scene
end Scatter
#print axioms Scatter.Scene.space
#print axioms Scatter.Scene.transient
#print axioms Scatter.Scene.occupied
#print axioms Scatter.Scene.fit
