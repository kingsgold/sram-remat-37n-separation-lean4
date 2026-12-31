import Capacity

-- Even if copies can fragment a version between reads, an ordered
-- contiguous read cannot exploit a short copy to change the base.
namespace Scatter
open Gap Gap.Unbounded Diamond Diamond.Node Diamond.Stage

variable {N B j t : Nat} {u : Run N B} {k l : Op} {i v : Block}

private theorem missing (cheap : volume (u.log j) < 1536) :
    ∃ r < stride s0, r ∉ marked (u.log j) s0 := by
  apply Classical.byContradiction
  intro no
  have cover : ∀ r ∈ List.range' 0 (stride s0), r ∈ marked (u.log j) s0 := by
    intro r mem
    have lt : r < stride s0 := by simp [List.mem_range'] at mem; omega
    exact Classical.byContradiction fun h => no ⟨r,lt,h⟩
  have many := chargeMany _ _ (indices _ _) cover
  rw [List.length_range'] at many
  change 1536 ≤ _ at many
  have bill := billed (u.log j)
  omega

structure Seen (u : Run N B) (j t : Nat) (k : Op) (v : Block) : Prop extends Live u j t k v where
  addr : ∀ a < width0 k, u.loc j (first k) v t a = u.origin j (first k) v + a

private theorem atStart (h : u.has j (first k) i) : Seen u j i.born k i :=
  ⟨⟨h,Nat.le_refl _,u.valid h⟩,fun _ a => u.born h a⟩

theorem pinnedRead (cheap : volume (u.log j) < 1536) (h : Live u j t k v)
    (line : Linear u j (first k) v t) : Seen u j t k v := by
  obtain ⟨r,lt,clean⟩ := missing cheap
  let x := u.origin j (first k) v
  let q := column (stride s0) r x
  have slice := sample (x := x) (q := q) (w := 1) lt (Nat.le_refl _) (Nat.lt_succ_self _)
  rw [Nat.mul_one] at slice
  let a := stride s0*q+r-x
  have w : stride s0 ≤ width0 k := by cases k <;> decide
  have idx : a < width0 k := by unfold a; omega
  have chosen : x+a = stride s0*q+r := by unfold a; omega
  have ok : (x+a)%stride s0 ∉ marked (u.log j) s0 := by
    rw [chosen,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    exact clean
  have key := untouched u h.has h.now idx ok
  obtain ⟨y,base⟩ := line
  rw [base a idx] at key
  have eq := Nat.add_right_cancel key
  exact ⟨h,fun b hb => (base b hb).trans (congrArg (· + b) eq)⟩

private theorem fetch (ordered : Ordered u) (cheap : volume (u.log j) < 1536)
    (h : u.has j (first k) i) (parent : Op) (p : parent ∈ parents k) :
    ∃ v, u.has j (first parent) v ∧ Reads i v ∧ Seen u j i.born parent v := by
  have m : first parent ∈ deps (first k) := List.mem_append_left _ (List.mem_map.mpr ⟨parent,p,rfl⟩)
  obtain ⟨v,live,r,q⟩ := ordered.1 h m
  exact ⟨v,live,r,pinnedRead cheap ⟨live,Nat.le_of_lt r.1,r.2⟩ q⟩

private theorem separate (a : Seen u j t k i) (b : Seen u j t l v) (ne : k ≠ l) :
    Gap.Sep (u.origin j (first k) i) (width0 k) (u.origin j (first l) v) (width0 l) := by
  apply Classical.byContradiction
  intro e
  unfold Gap.Sep at e
  let x := u.origin j (first k) i
  let y := u.origin j (first l) v
  have pos : 0 < width0 k := by cases k <;> decide
  have pos' : 0 < width0 l := by cases l <;> decide
  have m : y-x < width0 k := by unfold x y; omega
  have n : x-y < width0 l := by unfold x y; omega
  apply u.distinct a.has b.has a.now b.now m n (.inr (.inl (by simp [first,ne])))
  rw [a.addr _ m,b.addr _ n]
  unfold x y
  omega

-- Neither uniqueness argument assumes a fixed address while idle.
private theorem sameA {left right : Op} {a b r w e : Block}
    (tight : B < 7744) (sz : width0 left = 1536) (lh : Op.H ≠ left) (la : Op.A ≠ left)
    (ha : u.has j (first .A) a) (hb : u.has j (first .A) b) (hr : u.has j (first left) r)
    (_hw : u.has j (first right) w) (ra : Reads r a) (wb : Reads w b)
    (er : Reads e r) (ew : Reads e w) (le : a.born ≤ b.born) : a=b := by
  obtain ⟨h,hh,bh⟩ := u.use (l := first .H) hb (by decide)
  have h0 : Live u j b.born .H h := ⟨hh,Nat.le_of_lt bh.1,bh.2⟩
  have b0 := (atStart hb).toLive
  apply Classical.byContradiction
  intro ne
  unfold Reads at *
  by_cases l : b.born ≤ a.last
  · have a0 : Live u j b.born .A a := ⟨ha,le,l⟩
    have bound := packThree h0 b0 a0 (.inl (by decide)) (.inl (by decide)) (.inr (Ne.symm ne))
    change 7680 ≤ B-64 at bound
    omega
  · have r0 : Live u j b.born left r := ⟨hr,by unfold During; omega⟩
    have bound := packThree h0 b0 r0 (.inl (by decide)) (.inl lh) (.inl la)
    rw [sz] at bound
    change 7680 ≤ B-64 at bound
    omega

private theorem sameB {b c d e f : Block} (tight : B < 7744)
    (hb : u.has j (first .B) b) (hc : u.has j (first .B) c) (hd : u.has j (first .D) d)
    (he : u.has j (first .E) e) (eb : Reads e b) (ed : Reads e d) (fc : Reads f c) (fe : Reads f e) : b=c := by
  apply Classical.byContradiction
  intro ne
  unfold Reads at *
  by_cases early : c.born ≤ e.born
  · have bound := packFour (atStart he).toLive ⟨hb,by unfold During; omega⟩
      ⟨hd,by unfold During; omega⟩ ⟨hc,by unfold During; omega⟩ ne
    omega
  · obtain ⟨p,hp,cp⟩ := u.use (l := first .P) hc (by decide)
    have e0 : Live u j c.born .E e := ⟨he,by unfold During; omega⟩
    have p0 : Live u j c.born .P p := ⟨hp,Nat.le_of_lt cp.1,cp.2⟩
    have bound := packThree e0 p0 (atStart hc).toLive (.inl (by decide)) (.inl (by decide)) (.inl (by decide))
    change 7680 ≤ B-64 at bound
    omega

theorem readCharge (ordered : Ordered u) (hj : j < N) (tight : B < 7744) :
    1536 ≤ volume (u.log j) := by
  apply Nat.le_of_not_gt
  intro cheap
  obtain ⟨o,ho⟩ := outputs u j hj
  obtain ⟨z,hz,_⟩ := u.use (l := tip s0) ho (by decide)
  obtain ⟨g,hg,_⟩ := u.use (l := first .G) hz (by decide)
  obtain ⟨f,hf,_,fg⟩ := fetch ordered cheap hg .F (by decide)
  obtain ⟨e,he,fe,ef⟩ := fetch ordered cheap hf .E (by decide)
  obtain ⟨c,hc,fc,cf⟩ := fetch ordered cheap hf .B (by decide)
  obtain ⟨b,hb,eb,be⟩ := fetch ordered cheap he .B (by decide)
  obtain ⟨d,hd,ed,de⟩ := fetch ordered cheap he .D (by decide)
  have eq := sameB tight hb hc hd he eb ed fc fe
  subst c
  obtain ⟨a,ha,ba,ab⟩ := fetch ordered cheap hb .A (by decide)
  obtain ⟨a',ha',da,ad⟩ := fetch ordered cheap hd .A (by decide)
  have eq' : a=a' := by
    rcases Nat.le_total a.born a'.born with l|l
    · exact sameA tight rfl (by decide) (by decide) ha ha' hb hd ba da eb ed l
    · exact (sameA tight rfl (by decide) (by decide) ha' ha hd hb da ba ed eb l).symm
  subst a'
  obtain ⟨h,hh,_,ah⟩ := fetch ordered cheap ha .H (by decide)
  obtain ⟨p,hp,_,bp⟩ := fetch ordered cheap hb .P (by decide)
  have fit : Gap.Fits 1536 (B-64) (u.origin j (first .H) h) (u.origin j (first .A) a)
      (u.origin j (first .P) p) (u.origin j (first .B) b) (u.origin j (first .D) d)
      (u.origin j (first .E) e) (u.origin j (first .F) f) (u.origin j (first .G) g) :=
    ⟨originBound u hh,originBound u ha,originBound u hp,originBound u hb,originBound u hd,
     originBound u he,originBound u hf,originBound u hg,separate ah (atStart ha) (by decide),
     separate ab bp (by decide),separate ab (atStart hb) (by decide),separate bp (atStart hb) (by decide),
     separate ad (atStart hd) (by decide),separate be de (by decide),separate be (atStart he) (by decide),
     separate de (atStart he) (by decide),separate cf (atStart hf) (by decide),
     separate ef (atStart hf) (by decide),separate fg (atStart hg) (by decide)⟩
  have := Gap.lower fit
  omega

end Scatter
#print axioms Scatter.pinnedRead
#print axioms Scatter.readCharge
