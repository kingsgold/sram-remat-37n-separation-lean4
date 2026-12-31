import Scatter

namespace Scatter
open Gap Gap.Unbounded Diamond Diamond.Node

-- The r-th column samples physical addresses r, r+u, r+2u, ... .
-- At birth any run of w*u consecutive bytes owns exactly w column cells.
def column (u r x : Nat) := (x+u-1-r)/u

private theorem firstCell {u r : Nat} (lt : r < u) (x : Nat) :
    x ≤ u*column u r x+r ∧ u*column u r x+r < x+u := by
  have div := Nat.mod_add_div (x+u-1-r) u
  have sm := Nat.mod_lt (x+u-1-r) (show 0 < u by omega)
  unfold column
  omega

theorem sample {u r x q w : Nat} (lt : r < u) (a : column u r x ≤ q)
    (b : q < column u r x+w) : x ≤ u*q+r ∧ u*q+r < x+u*w := by
  have h := firstCell lt x
  have lo := Nat.mul_le_mul_left u a
  have hi := Nat.mul_le_mul_left u (show q+1 ≤ column u r x+w from b)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hi
  omega

theorem four {u r x w cap : Nat} (lt : r < u) (bound : x+u*w ≤ cap) (short : cap ≤ 4*u+r) :
    column u r x+w ≤ 4 := by
  have h := firstCell lt x
  apply Nat.le_of_not_gt
  intro gt
  have too := Nat.mul_le_mul_left u (show 5 ≤ column u r x+w from gt)
  rw [Nat.mul_add] at too
  omega

abbrev stride (i : Stage) := 64*unit i
private theorem units (i : Stage) (k : Op) : 64*width (core i k) = stride i * size 1 k := by
  cases i <;> cases k <;> decide

variable {N B j r : Nat} {s : Run N B} {i : Stage}

private def fixed (s : Run N B) (j : Nat) (i : Stage) (r : Nat) (k : Op) (v : Block) :=
  {v with pos := column (stride i) r (s.origin j (core i k) v)}

private theorem present {k : Op} {v : Block} {t q : Nat}
    (lt : r < stride i) (fresh : r ∉ marked (s.log j) i)
    (h : s.has j (core i k) v) (live : During v t)
    (a : (fixed s j i r k v).pos ≤ q) (b : q < (fixed s j i r k v).pos+size 1 k) :
    ∃ index < 64*width (core i k), s.loc j (core i k) v t index = stride i*q+r := by
  let start := s.origin j (core i k) v
  have inside := sample (x := start) (w := size 1 k) lt a b
  let ix := stride i*q+r-start
  have inRange : ix < 64*width (core i k) := by rw [units]; unfold ix; omega
  have eq : start+ix = stride i*q+r := by unfold ix; omega
  have clean : (start+ix) % stride i ∉ marked (s.log j) i := by
    rw [eq,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    exact fresh
  exact ⟨ix,inRange,(untouched s h live inRange clean).trans eq⟩

-- A single untouched short column gives an ordinary immutable four-slot
-- execution. This projection does not assume that a read is contiguous.
theorem columnRun (hj : j < N) (lt : r < stride i) (short : B-64 ≤ 4*stride i+r)
    (clean : r ∉ marked (s.log j) i) : Nonempty (Schedule 1 4) := by
  refine ⟨{has := fun k z => ∃ v, s.has j (core i k) v ∧ fixed s j i r k v = z
           valid := ?_, bound := ?_, separate := ?_, use := ?_, sink := ?_}⟩
  · rintro k _ ⟨v,h,rfl⟩
    change v.born ≤ v.last
    exact s.valid h
  · rintro k _ ⟨v,h,rfl⟩
    have hd := originBound s h
    rw [units] at hd
    exact four lt hd short
  · rintro k l _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩ diff vw wv
    let t := max v.born w.born
    have vv := s.valid hv
    have ww := s.valid hw
    change v.born ≤ w.last at vw
    change w.born ≤ v.last at wv
    have a : During v t := by unfold During t; omega
    have b : During w t := by unfold During t; omega
    apply Classical.byContradiction
    intro overlap
    unfold Gap.Sep at overlap
    let q := max (fixed s j i r k v).pos (fixed s j i r l w).pos
    have pk : 0 < size 1 k := by cases k <;> decide
    have pl : 0 < size 1 l := by cases l <;> decide
    obtain ⟨x,hx,ex⟩ := present (q := q) lt clean hv a (by unfold q; omega) (by unfold q; omega)
    obtain ⟨y,hy,ey⟩ := present (q := q) lt clean hw b (by unfold q; omega) (by unfold q; omega)
    apply s.distinct hv hw a b hx hy _ (ex.trans ey.symm)
    by_cases e : k = l
    · subst l
      exact .inr (.inr (.inl fun eq => by subst w; simp at diff))
    · exact .inr (.inl (by simp [e]))
  · rintro k _ l ⟨v,h,rfl⟩ mem
    have dep : core i l ∈ deps (core i k) := List.mem_append_left _ (List.mem_map.mpr ⟨l,mem,rfl⟩)
    obtain ⟨w,hw,read⟩ := s.use h dep
    exact ⟨_,⟨w,hw,rfl⟩,read⟩
  · obtain ⟨o,ho⟩ := outputs s j hj
    obtain ⟨z,hz,_⟩ := s.use (l := tip i) ho (by cases i <;> decide)
    obtain ⟨g,hg,_⟩ := s.use (l := core i Op.G) hz (by simp [deps])
    exact ⟨_,g,hg,rfl⟩

theorem mustTouch (s : Run N B) (hj : j < N) (lt : r < stride i) (short : B-64 ≤ 4*stride i+r) :
    r ∈ marked (s.log j) i := by
  apply Classical.byContradiction
  intro no
  have cap := (sharp 1 4).mp (columnRun hj lt short no)
  omega

end Scatter
#print axioms Scatter.sample
#print axioms Scatter.four
#print axioms Scatter.columnRun
#print axioms Scatter.mustTouch
