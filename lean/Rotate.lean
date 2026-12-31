import Affine

namespace Scatter
open Gap Gap.Unbounded Diamond

abbrev left (p : Layout) (r : Row) (d : Nat) := (p r).src.val d
abbrev right (p : Layout) (r : Row) (d : Nat) := (p r).next.val d

structure Room (p : Layout) (r : Row) (d C : Nat) : Prop where
  le : left p r d ≤ right p r d
  short : right p r d ≤ left p r d + len r
  fit : right p r d + len r ≤ C
  early : r.birth < 2 → 512 ≤ left p r d
  late : 80 ≤ r.last → right p r d + len r ≤ 512
  charged : left p r d < right p r d → r.cut < r.last

variable {p : Layout} {r q : Row} {cap : Line} {d C t j a b : Nat}

private theorem shiftLimit {x y : Line} {w : Nat} (hd : d ≤ 255)
    (zero : y.val 0 ≤ x.val 0+w) (full : y.val 255 ≤ x.val 255+w) : y.val d ≤ x.val d+w := by
  cases x with | mk _ i =>
    cases y with | mk _ k =>
      cases i <;> cases k <;> simp [Line.val] at zero full ⊢ <;> omega

theorem room (hd : d ≤ 255) (enough : cap.val d ≤ C) (ok : sane cap p r = true) : Room p r d C := by
  simp only [sane,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩ := ok
  refine ⟨throughout hd a1,shiftLimit hd a6 a7,Nat.le_trans (throughout hd a2) enough,?_,?_,?_⟩
  · intro h
    exact throughout hd (a4.resolve_left (by omega))
  · intro h
    exact throughout hd (a5.resolve_left (by omega))
  · intro lt
    exact a3.resolve_right (fun t => (Nat.not_le_of_lt lt) (throughout hd t))

-- Copy only the prefix of length y-x to the free interval following the
-- source. The remainder keeps both its logical indices and its addresses.
def locate (p : Layout) (r : Row) (d j t a : Nat) : Nat :=
  if 80*j+r.cut < t ∧ a < right p r d-left p r d then left p r d+len r+a else left p r d+a

def command (p : Layout) (r : Row) (d j : Nat) : Copy :=
  ⟨r.n,80*j+r.cut,left p r d,right p r d-left p r d,left p r d+len r⟩

theorem copySpace (h : Room p r d C) (j : Nat) :
    let e := command p r d j
    e.src + e.len ≤ e.dst ∧ e.dst + e.len ≤ C ∧
    ∀ k < e.len, locate p r d j e.tick k = e.src+k ∧ locate p r d j (e.tick+1) k = e.dst+k := by
  have le := h.le
  have sh := h.short
  have fit := h.fit
  simp only [command,locate]
  refine ⟨by omega,by omega,?_⟩
  intro k l
  simp [l]

theorem injective (h : Room p r d C) (ia : a < len r) (ib : b < len r) (ne : a ≠ b) (j t : Nat) :
    locate p r d j t a ≠ locate p r d j t b := by
  have sh := h.short
  unfold locate
  split <;> split <;> omega

theorem atBirth (h : River.port r) (p : Layout) (d j a : Nat) :
    locate p r d j (River.placed j r).born a = left p r d+a := by
  have le := h.2.1
  simp [locate,River.placed,Nat.not_lt_of_ge le]

theorem belongs (h : Room p r d C) (live : During (River.placed j r) t) (idx : a < len r) :
    ∃ x, View p r (t-80*j) x ∧ x.val d ≤ locate p r d j t a ∧ locate p r d j t a < x.val d+len r := by
  have le := h.le
  have sh := h.short
  simp only [During,River.placed] at live
  by_cases prior : t ≤ 80*j+r.cut
  · refine ⟨(p r).src,.inl ⟨by omega,rfl⟩,?_⟩
    change left p r d ≤ _ ∧ _ < left p r d+len r
    unfold locate
    split <;> omega
  · refine ⟨(p r).next,.inr ⟨by omega,rfl⟩,?_⟩
    change right p r d ≤ _ ∧ _ < right p r d+len r
    unfold locate
    split <;> omega

theorem viewRange (h : Room p r d C) {x : Line} (v : View p r t x) :
    left p r d ≤ x.val d ∧ x.val d ≤ right p r d := by
  rcases v with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨Nat.le_refl _,h.le⟩
  · exact ⟨h.le,Nat.le_refl _⟩

theorem motion (h : Room p r d C) (ne : locate p r d j t a ≠ locate p r d j (t+1) a) :
    r.cut < r.last ∧ Covers (command p r d j) r.n t (locate p r d j t a) (locate p r d j (t+1) a) := by
  have both : t = 80*j+r.cut ∧ a < right p r d-left p r d := by
    unfold locate at ne
    split at ne <;> split at ne <;> first | contradiction | omega
  refine ⟨h.charged (by omega),?_⟩
  simp [Covers,command,locate,both.1,both.2] <;> omega

end Scatter
#print axioms Scatter.room
#print axioms Scatter.copySpace
#print axioms Scatter.injective
#print axioms Scatter.atBirth
#print axioms Scatter.belongs
#print axioms Scatter.viewRange
#print axioms Scatter.motion
