import Tables

namespace Diamond
open Gap Gap.Unbounded

-- Distinct names: no rematerialization at all. Distinct action times:
-- each allocation, relocation, and release has its own tick. For the
-- result, the reserved final tick denotes the end of observation.
def times (r : Row) := r.birth :: r.last :: (if r.cut < r.last then [r.cut] else [])

def Serial (rs : List Row) : Prop :=
  rs.length = 37 ∧ (rs.map Row.n).Nodup ∧ (rs.flatMap times).Nodup

instance (rs : List Row) : Decidable (Serial rs) := by unfold Serial; infer_instance

theorem seq96 : Serial plan96 := by decide +kernel
theorem seq105 : Serial plan105 := by decide +kernel
theorem seq106 : Serial plan106 := by decide +kernel
theorem seq107 : Serial plan107 := by decide +kernel
theorem seq108 : Serial plan108 := by decide +kernel
theorem seq110 : Serial plan110 := by decide +kernel
theorem seq111 : Serial plan111 := by decide +kernel
theorem seq115 : Serial plan115 := by decide +kernel
theorem seq116 : Serial plan116 := by decide +kernel
theorem seq120 : Serial plan120 := by decide +kernel

-- For arbitrary pairs of occupied segments, not only the primary address
-- at each run, including the transient destination during a copy.
theorem transient {r q : Row} {x y : Block} {t : Nat}
    (ok : r.checkPair q = true) (mx : x ∈ r.segments) (my : y ∈ q.segments)
    (a : During x t) (b : During y t) (va : r.birth ≤ r.cut ∧ r.cut ≤ r.last)
    (vb : q.birth ≤ q.cut ∧ q.cut ≤ q.last) :
    Gap.Sep x.pos (width r.n) y.pos (width q.n) := by
  have inside {u : Row} {z : Block} (m : z ∈ u.segments) (d : During z t)
      (v : u.birth ≤ u.cut ∧ u.cut ≤ u.last) : u.birth ≤ t ∧ t ≤ u.last := by
    unfold Row.segments at m
    split at m <;> simp at m
    · rcases m with rfl | rfl <;> simp only [During] at d <;> omega
    · subst z; simp only [During] at d; omega
  have ha := inside mx a va
  have hb := inside my b vb
  simp [Row.checkPair] at ok
  rcases ok with (bad|bad)|yes
  · omega
  · omega
  have sep := yes x mx y my
  simp only [Row.conflictFree,Row.separated,Bool.or_eq_true,decide_eq_true_eq] at sep
  unfold Gap.Sep
  unfold During at a b
  omega

end Diamond
#print axioms Diamond.transient
#print axioms Diamond.seq96
#print axioms Diamond.seq105
#print axioms Diamond.seq106
#print axioms Diamond.seq107
#print axioms Diamond.seq108
#print axioms Diamond.seq110
#print axioms Diamond.seq111
#print axioms Diamond.seq115
#print axioms Diamond.seq116
#print axioms Diamond.seq120
