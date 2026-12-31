import Frontier

namespace Diamond
open Gap Gap.Unbounded Node

/- A sufficient certificate language: at most one move per row. The two
   segments both include the copy tick, so the destination must fit while
   the old source is still allocated. No restriction on the lower bound. -/
structure Row where
  n : Node
  birth : Nat
  last : Nat
  src : Nat
  cut : Nat
  dst : Nat

namespace Row

def id (r : Row) : Block := ⟨r.birth,r.last,r.src⟩
def atTime (r : Row) (t : Nat) := if t ≤ r.cut then r.src else r.dst
def events (r : Row) : List Move := if r.cut < r.last then [⟨r.n,r.cut⟩] else []
def segments (r : Row) : List Block :=
  ⟨r.birth,r.cut,r.src⟩ :: (if r.cut < r.last then [⟨r.cut,r.last,r.dst⟩] else [])

def separated (x w y v : Nat) : Bool := decide (x+w ≤ y) || decide (y+v ≤ x)

def conflictFree (x : Block) (w : Nat) (y : Block) (v : Nat) : Bool :=
  decide (x.last < y.born) || decide (y.last < x.born) || separated x.pos w y.pos v

def checkPair (r q : Row) : Bool :=
  decide (r.last < q.birth) || decide (q.last < r.birth) ||
  r.segments.all (fun x => q.segments.all (fun y => conflictFree x (width r.n) y (width q.n)))

def valid (r : Row) (rs : List Row) (c : Nat) : Bool :=
  decide (r.birth ≤ r.cut) && decide (r.cut ≤ r.last) &&
  decide (r.src+width r.n ≤ c) && decide (r.dst+width r.n ≤ c) &&
  (decide (r.cut = r.last) || separated r.src (width r.n) r.dst (width r.n)) &&
  (deps r.n).all fun d => rs.any fun q =>
    decide (q.n=d) && decide (q.birth < r.birth) && decide (r.birth ≤ q.last)

theorem validSpec {rs c} {r : Row} (h : valid r rs c = true) :
    r.id.born ≤ r.id.last ∧
    (∀ t, r.atTime t + width r.n ≤ c) ∧
    (∀ d ∈ deps r.n, ∃ q ∈ rs, q.n = d ∧ Reads r.id q.id) := by
  simp [valid] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,s⟩,t⟩,_⟩,reads⟩ := h
  refine ⟨Nat.le_trans a b,?_,?_⟩
  · intro clock
    unfold atTime
    split <;> assumption
  · intro d m
    obtain ⟨q,hq,⟨name,lt⟩,ge⟩ := reads d m
    exact ⟨q,hq,name,lt,ge⟩

private theorem segment {r : Row} {t : Nat} (live : During r.id t) :
    ∃ x ∈ r.segments, During x t ∧ x.pos = r.atTime t := by
  simp only [During,id] at live
  by_cases e : t ≤ r.cut
  · exact ⟨⟨r.birth,r.cut,r.src⟩,by simp [segments],⟨live.1,e⟩,by simp [atTime,e]⟩
  · have move : r.cut < r.last := by omega
    exact ⟨⟨r.cut,r.last,r.dst⟩,by simp [segments,move],⟨by simp; omega,live.2⟩,by simp [atTime,e]⟩

theorem safePair {r q : Row} {t : Nat} (h : checkPair r q = true) (a : During r.id t) (b : During q.id t) :
    Gap.Sep (r.atTime t) (width r.n) (q.atTime t) (width q.n) := by
  obtain ⟨x,mx,ax,ex⟩ := segment a
  obtain ⟨y,my,by',ey⟩ := segment b
  simp [checkPair] at h
  rcases h with (bad|bad)|yes
  · simp only [During,id] at a b; omega
  · simp only [During,id] at a b; omega
  have sep := yes x mx y my
  simp only [conflictFree,separated,Bool.or_eq_true,decide_eq_true_eq] at sep
  rw [←ex,←ey]
  unfold Gap.Sep
  unfold During at ax by'
  omega

-- Source and destination coexist at the cut. The pair check also reserves
-- both intervals against every segment of every other live row.
theorem double {rs : List Row} {c : Nat} {r : Row} (ok : r.valid rs c = true) (m : r.cut < r.last) :
    r.src + width r.n ≤ c ∧ r.dst + width r.n ≤ c ∧ Gap.Sep r.src (width r.n) r.dst (width r.n) := by
  simp [valid,separated] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,d⟩,_⟩ := ok
  exact ⟨a,b,d.resolve_left (Nat.ne_of_lt m)⟩

end Row

def apart : List Row → Bool
  | [] => true
  | r::tail => tail.all (Row.checkPair r) && apart tail

private theorem pairSpec {rs : List Row} (ok : apart rs = true) {r q : Row} (mr : r ∈ rs) (mq : q ∈ rs)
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

def moves (rs : List Row) := rs.flatMap Row.events

def verified (rs : List Row) (c : Nat) : Bool :=
  (rs.any fun r => decide (r.n=out)) && (rs.all fun r => r.valid rs c) && apart rs

def accepted (rs : List Row) (c m t : Nat) : Bool := verified rs c &&
  decide ((moves rs).length ≤ m) && decide (64*payload (moves rs) ≤ t)

private def Contains (rs : List Row) (n : Node) (i : Block) := ∃ r ∈ rs, r.n = n ∧ r.id = i

private noncomputable def pick (rs : List Row) (n : Node) (i : Block) : Row := by
  classical
  exact if h : Contains rs n i then Classical.choose h else ⟨n,0,0,0,0,0⟩

private theorem picked {rs n i} (h : Contains rs n i) :
    pick rs n i ∈ rs ∧ (pick rs n i).n = n ∧ (pick rs n i).id = i := by
  unfold pick
  rw [dite_eq_left h]
  exact Classical.choose_spec h

-- A successful row replay constructs a versioned execution in any larger arena.
theorem realize {rs : List Row} {c C : Nat} (h : verified rs c = true) (more : c ≤ C) :
    ∃ s : Exec C, s.log = moves rs := by
  simp only [verified,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨outRow,outMem,outEq⟩,valid⟩,sep⟩ := h
  refine ⟨{ has := Contains rs
            valid := ?_, use := ?_, sink := ⟨_,outRow,outMem,outEq,rfl⟩
            addr := fun n i => (pick rs n i).atTime
            bound := ?_, sep := ?_, log := moves rs, paid := ?_ },rfl⟩
  · rintro k i ⟨r,m,rfl,rfl⟩
    exact (Row.validSpec (valid r m)).1
  · rintro k i d ⟨r,m,rfl,rfl⟩ dep
    obtain ⟨q,mq,name,read⟩ := (Row.validSpec (valid r m)).2.2 d dep
    exact ⟨q.id,⟨q,mq,name,rfl⟩,read⟩
  · intro k i t hi _
    obtain ⟨m,name,_⟩ := picked hi
    have bound := (Row.validSpec (valid _ m)).2.1 t
    rw [name] at bound
    exact Nat.le_trans bound more
  · intro k l i j t hi hj diff a b
    obtain ⟨m,name,id⟩ := picked hi
    obtain ⟨m',name',id'⟩ := picked hj
    have ne : pick rs k i ≠ pick rs l j := by
      intro eq
      rw [eq] at name id
      exact diff.elim (fun e => e (name.symm.trans name')) (fun e => e (id.symm.trans id'))
    rw [←id] at a
    rw [←id'] at b
    have safe : Gap.Sep ((pick rs k i).atTime t) (width (pick rs k i).n)
        ((pick rs l j).atTime t) (width (pick rs l j).n) := by
      rcases pairSpec sep m m' ne with xy|yx
      · exact Row.safePair xy a b
      · exact Or.symm (Row.safePair yx b a)
    rw [name,name'] at safe
    exact safe
  · intro k i t hi _ b change
    obtain ⟨m,name,id⟩ := picked hi
    let r := pick rs k i
    change r.atTime t ≠ r.atTime (t+1) at change
    have et : t = r.cut := by
      unfold Row.atTime at change
      split at change <;> split at change <;> first | contradiction | omega
    rw [←id] at b
    change During r.id (t+1) at b
    have lt : r.cut < r.last := by simp only [During,Row.id] at b; omega
    refine ⟨⟨r.n,r.cut⟩,List.mem_flatMap.mpr ⟨r,m,?_⟩,name,et.symm⟩
    simp [Row.events,lt]

end Diamond
#print axioms Diamond.Row.validSpec
#print axioms Diamond.Row.safePair
#print axioms Diamond.Row.double
#print axioms Diamond.realize
