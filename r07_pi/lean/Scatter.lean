import Switch

/- Split-copy relaxation on exactly the same connected graph. Addresses
   count bytes in the suffix after the one shared pinned 64-byte page. -/
namespace Scatter
open Gap Gap.Unbounded Diamond Diamond.Node Diamond.Stage

structure Copy where
  name : Node
  tick : Nat
  src : Nat
  len : Nat
  dst : Nat

def volume (log : List Copy) := (log.map Copy.len).sum

def Covers (e : Copy) (n : Node) (t a b : Nat) :=
  e.name = n ∧ e.tick = t ∧ e.src ≤ a ∧ a < e.src+e.len ∧ b = e.dst+(a-e.src)

-- Logical indices survive a copy. Production is contiguous. Reads need
-- not be contiguous; even arbitrarily many scattered pieces are allowed.
-- The lower bound does not charge any temporary space during movement.
structure Run (N B : Nat) where
  has : Nat → Node → Block → Prop
  index : ∀ {j n i}, has j n i → j < N
  valid : ∀ {j n i}, has j n i → i.born ≤ i.last
  use : ∀ {j n i l}, has j n i → l ∈ deps n → ∃ v, has j l v ∧ Reads i v
  link : ∀ {j i}, has (j+1) River.entry i → ∃ v, has j out v ∧ Reads i v
  sink : 0 < N → ∃ o, has (N-1) out o
  origin : Nat → Node → Block → Nat
  loc : Nat → Node → Block → Nat → Nat → Nat
  born : ∀ {j n i a}, has j n i → a < 64*width n → loc j n i i.born a = origin j n i + a
  fit : ∀ {j n i t a}, has j n i → During i t → a < 64*width n → loc j n i t a < B-64
  distinct : ∀ {j k n l i v t a b}, has j n i → has k l v → During i t → During v t →
    a < 64*width n → b < 64*width l → j ≠ k ∨ n ≠ l ∨ i ≠ v ∨ a ≠ b → loc j n i t a ≠ loc k l v t b
  log : Nat → List Copy
  charge : ∀ {j n i t a}, has j n i → During i t → During i (t+1) → a < 64*width n →
    loc j n i t a ≠ loc j n i (t+1) a → ∃ e ∈ log j, Covers e n t (loc j n i t a) (loc j n i (t+1) a)

def total (log : Nat → List Copy) (price : List Copy → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total log price n + price (log n)

def Feasible (N B M T : Nat) := ∃ s : Run N B, total s.log List.length N ≤ M ∧ total s.log volume N ≤ T

variable {N B : Nat}

-- The same sink-to-entry ancestry as River, now without interval addresses.
theorem outputs (s : Run N B) (j : Nat) (hj : j < N) : ∃ o, s.has j out o := by
  suffices ∀ d k, k+d+1 = N → ∃ v, s.has k out v from this (N-j-1) j (by omega)
  intro d
  induction d with
  | zero =>
    intro k h
    rw [show k = N-1 by omega]
    exact s.sink (by omega)
  | succ d ih =>
    intro k h
    obtain ⟨o,ho⟩ := ih (k+1) (by omega)
    obtain ⟨z,hz,_⟩ := s.use (l := tip s0) ho (by decide)
    obtain ⟨g,hg,_⟩ := s.use (l := core s0 Op.G) hz (by decide)
    obtain ⟨f,hf,_⟩ := s.use (l := core s0 Op.F) hg (by decide)
    obtain ⟨b,hb,_⟩ := s.use (l := core s0 Op.B) hf (by decide)
    obtain ⟨a,ha,_⟩ := s.use (l := core s0 Op.A) hb (by decide)
    obtain ⟨i,hi,_⟩ := s.use (l := River.entry) ha (by decide)
    obtain ⟨v,hv,_⟩ := s.link hi
    exact ⟨v,hv⟩

theorem originBound (s : Run N B) {j : Nat} {n : Node} {i : Block} (h : s.has j n i) :
    s.origin j n i + 64*width n ≤ B-64 := by
  have w : 0 < width n := by
    cases n with
    | core st k => cases st <;> cases k <;> decide
    | tip | out => exact Nat.zero_lt_succ _
  have idx : 64*width n-1 < 64*width n := by omega
  have bd := s.fit h ⟨Nat.le_refl _,s.valid h⟩ idx
  rw [s.born h idx] at bd
  omega

-- Only the chosen core contributes marks to its own residue columns.
def marked (log : List Copy) (i : Stage) : List Nat :=
  log.flatMap fun e => if owner e.name = some i then
    (List.range e.len).map (fun b => (e.src+b) % (64*unit i)) else []

theorem untouched (s : Run N B) {j : Nat} {i : Stage} {k : Op} {v : Block} {a t : Nat}
    (h : s.has j (core i k) v) (live : During v t) (idx : a < 64*width (core i k))
    (clean : (s.origin j (core i k) v+a) % (64*unit i) ∉ marked (s.log j) i) :
    s.loc j (core i k) v t a = s.origin j (core i k) v+a := by
  induction t with
  | zero =>
    have b : v.born = 0 := Nat.eq_zero_of_le_zero live.1
    rw [←b]; exact s.born h idx
  | succ t ih =>
    by_cases b : v.born = t+1
    · rw [←b]; exact s.born h idx
    have prior : During v t := by unfold During at *; omega
    have old := ih prior
    by_cases eq : s.loc j (core i k) v t a = s.loc j (core i k) v (t+1) a
    · exact eq.symm.trans old
    obtain ⟨e,m,n,_,lo,hi,_⟩ := s.charge h prior live idx eq
    rw [old] at lo hi
    apply False.elim
    apply clean
    refine List.mem_flatMap.mpr ⟨e,m,?_⟩
    simp only [n,owner,ite_true]
    refine List.mem_map.mpr ⟨s.origin j (core i k) v+a-e.src,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.add_sub_of_le lo]

end Scatter
#print axioms Scatter.outputs
#print axioms Scatter.originBound
#print axioms Scatter.untouched
