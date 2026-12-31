import River

namespace River
open Gap Gap.Unbounded Diamond Diamond.Node

-- Adjacent stages start 80 ticks apart. At ticks 80/81 the only old
-- action is the output release (81); the next entry reads at 80.
def prepare (r : Row) : Row :=
  {r with birth := if r.n = entry then 0 else r.birth + 1
          last := if r.n = out then 81 else r.last + 1
          cut := if r.n = out then 81 else r.cut + 1}

def port (r : Row) : Prop :=
  r.birth < 80 ∧ r.birth ≤ r.cut ∧ r.cut ≤ r.last ∧ r.last ≤ 81 ∧
  (r.n = entry → r.birth = 0) ∧ (r.n = out → r.last = 81) ∧
  (r.birth < 2 → r.n = entry ∧ 2 ≤ r.cut ∧ 8 ≤ r.src ∧ 8 ≤ r.dst) ∧
  (80 ≤ r.last → r.n = out ∧ r.cut = 81 ∧ r.src+width r.n ≤ 8 ∧ r.dst+width r.n ≤ 8)

instance (r : Row) : Decidable (port r) := by unfold port; infer_instance

def Ready (rs : List Row) := Serial rs ∧ rs.all (fun r => decide (port r)) = true
instance (rs : List Row) : Decidable (Ready rs) := by unfold Ready; infer_instance

theorem ports {rs : List Row} (check : Ready rs) {r : Row} (m : r ∈ rs) : port r :=
  of_decide_eq_true (List.all_eq_true.mp check.2 r m)

def Good (B : Nat) (rs : List Row) := Ready rs ∧ ∃ c, verified rs c = true ∧ c ≤ B/64-1

theorem localValid {B : Nat} {rs : List Row} (ok : Good B rs) {r : Row} (m : r ∈ rs) :
    r.id.born ≤ r.id.last ∧ (∀ t, r.atTime t + width r.n ≤ B/64-1) ∧
    (∀ d ∈ deps r.n, ∃ q ∈ rs, q.n = d ∧ Reads r.id q.id) := by
  obtain ⟨c,h,cap⟩ := ok.2
  simp only [verified,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨v,b,e⟩ := Row.validSpec (h.1.2 r m)
  exact ⟨v,fun t => Nat.le_trans (b t) cap,e⟩

theorem localOut {B : Nat} {rs : List Row} (ok : Good B rs) : ∃ r ∈ rs, r.n = out := by
  obtain ⟨c,h,_⟩ := ok.2
  simp only [verified,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  exact h.1.1

private theorem order {rs : List Row} (ok : apart rs = true) {r q : Row} (mr : r ∈ rs) (mq : q ∈ rs)
    (ne : r ≠ q) : Row.checkPair r q = true ∨ Row.checkPair q r = true := by
  induction rs with
  | nil => simp at mr
  | cons x xs ih =>
    simp only [apart,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp mr with rfl | a
    · rcases List.mem_cons.mp mq with rfl | b
      · contradiction
      · exact .inl (ok.1 q b)
    · rcases List.mem_cons.mp mq with rfl | b
      · exact .inr (ok.1 r a)
      · exact ih ok.2 a b

theorem localApart {B t : Nat} {rs : List Row} (ok : Good B rs) {r q : Row}
    (mr : r ∈ rs) (mq : q ∈ rs) (ne : r ≠ q) (a : During r.id t) (b : During q.id t) :
    Gap.Sep (r.atTime t) (width r.n) (q.atTime t) (width q.n) := by
  obtain ⟨c,h,_⟩ := ok.2
  simp only [verified,Bool.and_eq_true] at h
  rcases order h.2 mr mq ne with l | v
  · exact Row.safePair l a b
  · exact Or.symm (Row.safePair v b a)

-- The port bound covers both source and destination, not just the
-- address used for the read in the unbounded-version relaxation.
theorem cross {r q : Row} {j k t : Nat} (a : port r) (b : port q) (lt : j < k)
    (x : t ≤ 80*j+r.last) (y : 80*k+q.birth ≤ t) :
    k = j+1 ∧ r.n = out ∧ q.n = entry ∧
    ∀ u ∈ [r.src,r.dst], ∀ v ∈ [q.src,q.dst], u + width r.n ≤ v := by
  obtain ⟨_,_,_,last,_,_,_,tail⟩ := a
  obtain ⟨_,_,_,_,_,_,head,_⟩ := b
  obtain ⟨no,_,so,do'⟩ := tail (by omega)
  obtain ⟨ni,_,si,di⟩ := head (by omega)
  exact ⟨by omega,no,ni,by simp; omega⟩

theorem tick {r : Row} (p : port r) {t : Nat} (m : t ∈ times r) : (t < 80 ∧ t ≠ 1) ∨ t = 81 := by
  obtain ⟨a,ac,b,c,e,_,front,d⟩ := p
  have portStart : r.birth < 2 → r.birth = 0 ∧ 2 ≤ r.cut :=
    fun l => ⟨e (front l).1,(front l).2.1⟩
  have portEnd : 80 ≤ r.last → r.cut = 81 := fun x => (d x).2.1
  unfold times at m
  split at m <;> simp at m <;> omega

-- Concrete interface checks include all 37 names and all action times.
theorem ready96 : Ready (plan96.map prepare) := by decide +kernel
theorem ready105 : Ready (plan105.map prepare) := by decide +kernel
theorem ready106 : Ready (plan106.map prepare) := by decide +kernel
theorem ready107 : Ready (plan107.map prepare) := by decide +kernel
theorem ready108 : Ready (plan108.map prepare) := by decide +kernel

end River
#print axioms River.ports
#print axioms River.localValid
#print axioms River.localOut
#print axioms River.localApart
#print axioms River.cross
#print axioms River.tick
#print axioms River.ready96
#print axioms River.ready105
#print axioms River.ready106
#print axioms River.ready107
#print axioms River.ready108
