import Obstruction

namespace Scatter
open Gap Gap.Unbounded Diamond

-- An address is constant or increases one byte for each extra byte of
-- capacity. Check the SAME inequality at the two ends, not a disjunction
-- that could change direction between them.
structure Line where
  x : Nat
  grow : Bool

def fixed (x : Nat) : Line := ⟨x,false⟩
def rising (x : Nat) : Line := ⟨x,true⟩
def Line.val (p : Line) (d : Nat) := if p.grow then p.x+d else p.x
def before (x : Line) (w : Nat) (y : Line) : Bool :=
  decide (x.val 0+w ≤ y.val 0) && decide (x.val 255+w ≤ y.val 255)

theorem throughout {x y : Line} {w d : Nat} (hd : d ≤ 255) (test : before x w y = true) :
    x.val d+w ≤ y.val d := by
  cases x with | mk a m =>
    cases y with | mk b n =>
      cases m <;> cases n <;> simp [before,Line.val] at test ⊢ <;> omega

structure Shift where
  src : Line
  next : Line

def still (x : Line) : Shift := ⟨x,x⟩
abbrev Layout := Row → Shift
abbrev len (r : Row) := 64*width r.n

def sane (cap : Line) (p : Layout) (r : Row) : Bool :=
  let a := (p r).src
  let b := (p r).next
  before a 0 b && before b (len r) cap &&
  (decide (r.cut < r.last) || before b 0 a) &&
  (decide (2 ≤ r.birth) || before (fixed 512) 0 a) &&
  (decide (r.last < 80) || before b (len r) (fixed 512)) &&
  decide (b.val 0 ≤ a.val 0 + len r) && decide (b.val 255 ≤ a.val 255 + len r)

def test (a b : Line) (w v : Nat) (left right start stop : Nat) : Bool :=
  decide (right < start) || decide (stop < left) || before a w b || before b v a

def pair (p : Layout) (r q : Row) : Bool :=
  decide (r.last < q.birth) || decide (q.last < r.birth) ||
  (test (p r).src (p q).src (len r) (len q) r.birth r.cut q.birth q.cut &&
   test (p r).src (p q).next (len r) (len q) r.birth r.cut q.cut q.last &&
   test (p r).next (p q).src (len r) (len q) r.cut r.last q.birth q.cut &&
   test (p r).next (p q).next (len r) (len q) r.cut r.last q.cut q.last)

def pairs (p : Layout) : List Row → Bool
  | [] => true
  | r::rs => rs.all (pair p r) && pairs p rs

def accepted (cap : Line) (p : Layout) (rs : List Row) : Bool := rs.all (sane cap p) && pairs p rs

-- At the copy tick, both views are reserved, including the destination.
def View (p : Layout) (r : Row) (t : Nat) (x : Line) :=
  (t ≤ r.cut ∧ x = (p r).src) ∨ (r.cut ≤ t ∧ x = (p r).next)

variable {p : Layout} {r q : Row} {d t : Nat} {x y : Line}

private theorem tested {l h a b w v : Nat} (hd : d ≤ 255) (good : test x y w v l h a b = true)
    (lt : l ≤ t) (th : t ≤ h) (at' : a ≤ t) (tb : t ≤ b) :
    Gap.Sep (x.val d) w (y.val d) v := by
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at good
  rcases good with ((bad|bad)|left)|right
  · omega
  · omega
  · exact .inl (throughout hd left)
  · exact .inr (throughout hd right)

private theorem compareRows (hd : d ≤ 255) (good : pair p r q = true)
    (a : During r.id t) (b : During q.id t) (u : View p r t x) (v : View p q t y) :
    Gap.Sep (x.val d) (len r) (y.val d) (len q) := by
  simp only [pair,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at good
  simp only [During,Row.id] at a b
  rcases good with (bad|bad)|⟨⟨⟨ab,ab'⟩,a'b⟩,a'b'⟩
  · omega
  · omega
  rcases u with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases v with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact tested hd ab a.1 h b.1 e
  · exact tested hd ab' a.1 h e b.2
  · exact tested hd a'b h a.2 b.1 e
  · exact tested hd a'b' h a.2 e b.2

theorem bothViews {rs : List Row} (hd : d ≤ 255) (ok : pairs p rs = true)
    (mr : r ∈ rs) (mq : q ∈ rs) (ne : r ≠ q)
    (a : During r.id t) (b : During q.id t) (u : View p r t x) (v : View p q t y) :
    Gap.Sep (x.val d) (len r) (y.val d) (len q) := by
  induction rs with
  | nil => simp at mr
  | cons z zs ih =>
    simp only [pairs,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp mr with rfl|m
    · rcases List.mem_cons.mp mq with rfl|m'
      · contradiction
      · exact compareRows hd (ok.1 q m') a b u v
    · rcases List.mem_cons.mp mq with rfl|m'
      · exact Or.symm (compareRows hd (ok.1 r m) b a v u)
      · exact ih ok.2 m m'

end Scatter
#print axioms Scatter.throughout
#print axioms Scatter.bothViews
