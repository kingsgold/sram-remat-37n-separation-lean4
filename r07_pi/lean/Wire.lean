import Templates

namespace Scatter
open Gap Gap.Unbounded Diamond Diamond.Node

variable {B N j : Nat} {s : Scene B}

private def Has (s : Scene B) (N j : Nat) (n : Node) (i : Block) :=
  j < N ∧ ∃ r ∈ s.rows, r.n = n ∧ River.placed j r = i

private noncomputable def select (s : Scene B) (N j : Nat) (n : Node) (i : Block) : Row := by
  classical
  exact if h : Has s N j n i then Classical.choose h.2 else ⟨n,0,0,0,0,0⟩

private theorem chosen {n : Node} {i : Block} (h : Has s N j n i) :
    select s N j n i ∈ s.rows ∧ (select s N j n i).n = n ∧ River.placed j (select s N j n i) = i := by
  unfold select
  rw [dite_eq_left h]
  exact Classical.choose_spec h.2

-- Ordered reads are a separate constraint: one ordered version of each
-- required input at the actual read suffices. Other times may be scattered.
def Linear (u : Run N B) (j : Nat) (n : Node) (i : Block) (t : Nat) :=
  ∃ x, ∀ a < 64*width n, u.loc j n i t a = x+a

def Ordered (u : Run N B) :=
  (∀ {j n i l}, u.has j n i → l ∈ deps n → ∃ v, u.has j l v ∧ Reads i v ∧ Linear u j l v i.born) ∧
  (∀ {j i}, u.has (j+1) River.entry i → ∃ v, u.has j out v ∧ Reads i v ∧ Linear u j out v i.born)

def Atomic (s : Scene B) := ∀ r ∈ s.rows,
  right s.plan r s.d = left s.plan r s.d ∨ right s.plan r s.d = left s.plan r s.d+len r

private theorem fullRead {u : Run N B}
    (all : ∀ {j n i t}, u.has j n i → During i t → Linear u j n i t) : Ordered u := by
  constructor
  · intro j n i l h dep
    obtain ⟨v,hv,r⟩ := u.use h dep
    exact ⟨v,hv,r,all hv ⟨Nat.le_of_lt r.1,r.2⟩⟩
  · intro j i h
    obtain ⟨v,hv,r⟩ := u.link h
    exact ⟨v,hv,r,all hv ⟨Nat.le_of_lt r.1,r.2⟩⟩

private theorem linearRow (atomic : Atomic s) {r : Row} (m : r ∈ s.rows) (j t : Nat) :
    ∃ x, ∀ a < len r, locate s.plan r s.d j t a = x+a := by
  rcases atomic r m with eq|eq
  · exact ⟨left s.plan r s.d,by simp [locate,eq]⟩
  by_cases past : 80*j+r.cut < t
  · refine ⟨left s.plan r s.d+len r,?_⟩
    intro a h
    simp [locate,eq,past,h]
  · exact ⟨left s.plan r s.d,by simp [locate,past]⟩

-- Reuse the serial read times and handoffs, but instantiate every byte
-- using the new placements. No whole-block address is assumed after birth.
theorem execute (s : Scene B) (N : Nat) : ∃ run : Run N B, run.log = s.log ∧ (Atomic s → Ordered run) := by
  refine ⟨{has := Has s N
           index := fun h => h.1
           valid := ?_, use := ?_, link := ?_, sink := ?_
           origin := fun j n i => left s.plan (select s N j n i) s.d
           loc := fun j n i => locate s.plan (select s N j n i) s.d j
           born := ?_, fit := ?_, distinct := ?_, log := s.log, charge := ?_},rfl,?_⟩
  · rintro j n i ⟨_,r,m,rfl,rfl⟩
    exact Nat.add_le_add_left (River.localValid s.timing m).1 _
  · rintro j n i l ⟨hj,r,m,rfl,rfl⟩ mem
    obtain ⟨q,mq,name,a,b⟩ := (River.localValid s.timing m).2.2 l mem
    exact ⟨_,⟨hj,q,mq,name,rfl⟩,Nat.add_lt_add_left a _,Nat.add_le_add_left b _⟩
  · rintro j i ⟨hj,r,m,name,rfl⟩
    obtain ⟨q,mq,nq⟩ := River.localOut s.timing
    have edge := River.connected (River.ports s.timing.1 mq) (River.ports s.timing.1 m) nq name j
    exact ⟨_,⟨Nat.lt_of_succ_lt hj,q,mq,nq,rfl⟩,edge.1⟩
  · intro pos
    obtain ⟨r,m,name⟩ := River.localOut s.timing
    exact ⟨_,by omega,r,m,name,rfl⟩
  · intro j n i a h _
    obtain ⟨m,_,e⟩ := chosen h
    have first := atBirth (River.ports s.timing.1 m) s.plan s.d j a
    rw [e] at first
    exact first
  · intro j n i t a h live idx
    obtain ⟨m,name,e⟩ := chosen h
    rw [←e] at live
    exact s.fit m live (a := a) (by unfold len; rw [name]; exact idx)
  · intro j k n l i v t a b hi hv ai av ia ib diff
    obtain ⟨m,name,id⟩ := chosen hi
    obtain ⟨m',name',id'⟩ := chosen hv
    rw [←id] at ai
    rw [←id'] at av
    apply s.occupied m m' _ ai av (by unfold len; rw [name]; exact ia) (by unfold len; rw [name']; exact ib)
    by_cases eq : j=k
    · subst k
      by_cases same : select s N j n i = select s N j l v
      · rw [same] at name id
        have e := name.symm.trans name'
        have e' := id.symm.trans id'
        exact .inr (.inr (by simpa [e,e'] using diff))
      exact .inr (.inl same)
    · exact .inl eq
  · intro j n i t a h _ _ _ ne
    obtain ⟨m,name,_⟩ := chosen h
    obtain ⟨moved,cover⟩ := motion (s.space m) ne
    refine ⟨_, List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,by simp [moved]⟩,rfl⟩,?_⟩
    exact ⟨cover.1.trans name,cover.2⟩
  · intro atomic
    apply fullRead
    intro j n i t h _
    obtain ⟨m,name,_⟩ := chosen h
    obtain ⟨x,hx⟩ := linearRow atomic m j t
    exact ⟨x,fun a ha => hx a (by unfold len; rw [name]; exact ha)⟩

private theorem constant {price : List Copy → Nat} {n : Nat}
    (fixed : ∀ j, price (s.log j) = n) : total s.log price N = N*n := by
  induction N with
  | zero => simp [total]
  | succ i ih => rw [total,ih,fixed,Nat.succ_mul]

theorem realize (s : Scene B) (N m t : Nat)
    (h : ∀ j, (s.log j).length = m ∧ volume (s.log j) = t) :
    Scatter.Feasible N B (N*m) (N*t) := by
  obtain ⟨run,e,_⟩ := execute s N
  refine ⟨run,?_,?_⟩
  · rw [e,constant (s := s) (price := List.length) (n := m) (fun j => (h j).1)]
    exact Nat.le_refl _
  · rw [e,constant (s := s) (price := volume) (n := t) (fun j => (h j).2)]
    exact Nat.le_refl _

def Readable (N B M T : Nat) := ∃ u : Run N B, Ordered u ∧
  total u.log List.length N ≤ M ∧ total u.log volume N ≤ T

theorem rigidSupply (s : Scene B) (atomic : Atomic s) (N m t : Nat)
    (h : ∀ j, (s.log j).length = m ∧ volume (s.log j) = t) :
    Readable N B (N*m) (N*t) := by
  obtain ⟨u,e,ok⟩ := execute s N
  refine ⟨u,ok atomic,?_,?_⟩
  · rw [e,constant (s := s) (price := List.length) (n := m) (fun j => (h j).1)]
    exact Nat.le_refl _
  · rw [e,constant (s := s) (price := volume) (n := t) (fun j => (h j).2)]
    exact Nat.le_refl _

end Scatter
#print axioms Scatter.rigidSupply
#print axioms Scatter.execute
#print axioms Scatter.realize
