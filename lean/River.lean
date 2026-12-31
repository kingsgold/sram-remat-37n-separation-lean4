import Absolute

/- A single connected DAG. Only the final output is requested. Versions
   from distinct stages share the same clock, byte arena and move log. -/
namespace River
open Gap Gap.Unbounded Diamond Diamond.Node Diamond.Stage
abbrev entry := core s0 Op.H
abbrev Charge := Nat × Move

structure Run (N B : Nat) where
  has : Nat → Node → Block → Prop
  index : ∀ {j n i}, has j n i → j < N
  valid : ∀ {j n i}, has j n i → i.born ≤ i.last
  use : ∀ {j n i l}, has j n i → l ∈ deps n → ∃ v, has j l v ∧ Reads i v
  link : ∀ {j i}, has (j+1) entry i → ∃ v, has j out v ∧ Reads i v
  sink : 0 < N → ∃ o, has (N-1) out o
  addr : Nat → Node → Block → Nat → Nat
  fit : ∀ {j n i t}, has j n i → During i t →
    64 ≤ addr j n i t ∧ addr j n i t + 64*width n ≤ B
  apart : ∀ {j k n l i v t}, has j n i → has k l v → j ≠ k ∨ n ≠ l ∨ i ≠ v →
    During i t → During v t → Gap.Sep (addr j n i t) (64*width n) (addr k l v t) (64*width l)
  log : List Charge
  paid : ∀ {j n i t}, has j n i → During i t → During i (t+1) →
    addr j n i t ≠ addr j n i (t+1) → ∃ e, (j,e) ∈ log ∧ e.node = n ∧ e.tick = t

def bytes (xs : List Charge) := 64 * payload (xs.map Prod.snd)

def Feasible (N B M T : Nat) := ∃ s : Run N B, s.log.length ≤ M ∧ bytes s.log ≤ T

-- This convolution will be a conclusion, not a constraint on a Run.
inductive Sum (B : Nat) : Nat → Nat → Nat → Prop where
  | nil : Sum B 0 0 0
  | next {n m t x y} : Sum B n m t → Diamond.Fits (B/64-1) x y → Sum B (n+1) (m+x) (t+y)

def Budget (N B M T : Nat) := ∃ m t, Sum B N m t ∧ m ≤ M ∧ t ≤ T

variable {N B M T : Nat}

-- Recover all earlier sinks along *actual* reads, one input of out suffices.
theorem requiresEntry (s : Run N B) {j : Nat} {o : Block} (ho : s.has j out o) :
    ∃ i, s.has j entry i := by
  obtain ⟨z,hz,_⟩ := s.use (l := tip s0) ho (by decide)
  obtain ⟨g,hg,_⟩ := s.use (l := core s0 Op.G) hz (by decide)
  obtain ⟨f,hf,_⟩ := s.use (l := core s0 Op.F) hg (by decide)
  obtain ⟨b,hb,_⟩ := s.use (l := core s0 Op.B) hf (by decide)
  obtain ⟨a,ha,_⟩ := s.use (l := core s0 Op.A) hb (by decide)
  obtain ⟨i,hi,_⟩ := s.use (l := entry) ha (by decide)
  exact ⟨i,hi⟩

theorem allSinks (s : Run N B) (j : Nat) (hj : j < N) : ∃ o, s.has j out o := by
  suffices ∀ d k, k+d+1 = N → ∃ v, s.has k out v from this (N-j-1) j (by omega)
  intro d
  induction d with
  | zero =>
    intro k h
    have e : k = N-1 := by omega
    rw [e]
    exact s.sink (by omega)
  | succ d ih =>
    intro k h
    obtain ⟨v,hv⟩ := ih (k+1) (by omega)
    obtain ⟨i,hi⟩ := requiresEntry s hv
    obtain ⟨o,ho,_⟩ := s.link hi
    exact ⟨o,ho⟩

def slice (xs : List Charge) (j : Nat) := (xs.filter (fun a => decide (a.1 = j))).map Prod.snd

def project (s : Run N B) (j : Nat) (hj : j < N) : Arena B where
  has := s.has j
  valid h := s.valid h
  use h m := s.use h m
  sink := allSinks s j hj
  addr := s.addr j
  fit h l := s.fit h l
  separate h k d a b := s.apart h k (.inr d) a b
  log := slice s.log j
  paid := by
    intro n i t h a b ne
    obtain ⟨e,m,k,u⟩ := s.paid h a b ne
    exact ⟨e,List.mem_map.mpr ⟨(j,e),List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩,k,u⟩

private def prefixLog (xs : List Charge) (n : Nat) := (xs.filter (fun a => decide (a.1 < n))).map Prod.snd

-- Filtering never bills a single move to multiple stages. This works
-- even if the original log is unsorted or contains irrelevant charges.
private theorem splitLog (xs : List Charge) (n : Nat) :
    (prefixLog xs (n+1)).length = (prefixLog xs n).length + (slice xs n).length ∧
    payload (prefixLog xs (n+1)) = payload (prefixLog xs n) + payload (slice xs n) := by
  induction xs with
  | nil => simp [prefixLog,slice,payload]
  | cons a xs ih =>
    by_cases low : a.1 < n
    · have lt : a.1 < n+1 := by omega
      have ne : a.1 ≠ n := by omega
      simp [prefixLog,slice,payload,low,lt,ne] at * <;> omega
    by_cases eq : a.1 = n
    · have lt : a.1 < n+1 := by omega
      simp [prefixLog,slice,payload,eq] at * <;> omega
    · have hi : ¬ a.1 < n+1 := by omega
      simp [prefixLog,slice,payload,low,eq,hi] at * <;> omega

private theorem subLog (xs : List Charge) (n : Nat) :
    (prefixLog xs n).length ≤ xs.length ∧ 64*payload (prefixLog xs n) ≤ bytes xs := by
  induction xs with
  | nil => simp [prefixLog,bytes,payload]
  | cons a xs ih =>
    by_cases low : a.1 < n <;> simp [prefixLog,bytes,payload,low] at * <;> omega

theorem lower (h : Feasible N B M T) : Budget N B M T := by
  obtain ⟨s,m,t⟩ := h
  have build (n : Nat) (hn : n ≤ N) :
      Sum B n (prefixLog s.log n).length (64*payload (prefixLog s.log n)) := by
    induction n with
    | zero =>
      have nil : prefixLog s.log 0 = [] := by simp [prefixLog]
      rw [nil]
      exact Sum.nil
    | succ n ih =>
      have j : n < N := hn
      have fit := (exactBytes B (slice s.log n).length (64*payload (slice s.log n))).mp
        ⟨project s n j,Nat.le_refl _,Nat.le_refl _⟩
      obtain ⟨l,p⟩ := splitLog s.log n
      rw [l,p,Nat.mul_add]
      exact Sum.next (ih (by omega)) fit
  have pay := subLog s.log N
  exact ⟨_,_,build N (Nat.le_refl _),Nat.le_trans pay.1 m,Nat.le_trans pay.2 t⟩

end River
#print axioms River.requiresEntry
#print axioms River.allSinks
#print axioms River.project
#print axioms River.lower
