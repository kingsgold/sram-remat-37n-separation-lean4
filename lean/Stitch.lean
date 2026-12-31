import Tiles

namespace River
open Gap Gap.Unbounded Diamond Diamond.Node

abbrev Tape := Nat → List Row

def tagged (j : Nat) (rs : List Row) : List Charge :=
  (moves rs).map (fun e => (j,⟨e.node,80*j+e.tick⟩))

def merged (p : Tape) : Nat → List Charge
  | 0 => []
  | n+1 => merged p n ++ tagged n (p n)

def Certified (p : Tape) (N B : Nat) := ∀ j < N, Good B (p j)

def SerialBudget (N B M T : Nat) := ∃ p, Certified p N B ∧
  (merged p N).length ≤ M ∧ bytes (merged p N) ≤ T

variable {p : Tape} {N B j k t : Nat} {r q : Row}

private theorem mergedMem (h : j < N) {m : Charge} (a : m ∈ tagged j (p j)) : m ∈ merged p N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [merged,List.mem_append]
    by_cases e : j = n
    · subst n; exact .inr a
    exact .inl (ih (by omega))

def placed (j : Nat) (r : Row) : Block := ⟨80*j+r.birth,80*j+r.last,r.src⟩

def absAddr (j : Nat) (r : Row) (t : Nat) := 64+64*r.atTime (t-80*j)

theorem onClock (a : During (placed j r) t) : During r.id (t-80*j) := by
  simp only [During,placed,Row.id] at *
  omega

-- All global action ticks are distinct across stages; local distinctness
-- is the Serial field of Ready. This includes the release after the read.
theorem noCollision {u v : Nat} (x : port r) (y : port q) (lt : j < k)
    (a : u ∈ times r) (b : v ∈ times q) : 80*j+u ≠ 80*k+v := by
  have h := tick x a
  have g := tick y b
  omega

private theorem diffBytes (x : port r) (y : port q) (lt : j < k)
    (a : During (placed j r) t) (b : During (placed k q) t) :
    absAddr j r t + 64*width r.n ≤ absAddr k q t := by
  have separate := (cross x y lt a.2 b.1).2.2.2
  have old : r.atTime (t-80*j) ∈ [r.src,r.dst] := by unfold Row.atTime; split <;> simp
  have new : q.atTime (t-80*k) ∈ [q.src,q.dst] := by unfold Row.atTime; split <;> simp
  have d := separate _ old _ new
  unfold absAddr
  omega

theorem globalApart (ok : Certified p N B) (hj : j < N) (hk : k < N)
    (mr : r ∈ p j) (mq : q ∈ p k) (ne : j ≠ k ∨ r ≠ q)
    (a : During (placed j r) t) (b : During (placed k q) t) :
    Gap.Sep (absAddr j r t) (64*width r.n) (absAddr k q t) (64*width q.n) := by
  have x := ports (ok j hj).1 mr
  have y := ports (ok k hk).1 mq
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact .inl (diffBytes x y lt a b)
  · subst k
    have d := localApart (ok j hj) mr mq (ne.resolve_left (fun e => e rfl)) (onClock a) (onClock b)
    unfold Gap.Sep absAddr at *
    omega
  · exact .inr (diffBytes y x gt b a)

-- Unlike a product of schedules, the predecessor output must be present
-- at the successor's allocation, and is released one tick later.
theorem connected (old : port r) (new : port q) (o : r.n = out) (i : q.n = entry) (j : Nat) :
    Reads (placed (j+1) q) (placed j r) ∧
    (placed j r).last = (placed (j+1) q).born + 1 := by
  have endr := old.2.2.2.2.2.1 o
  have first := new.2.2.2.2.1 i
  have born := old.1
  simp only [Reads,placed]
  omega

private def Used (p : Tape) (N j : Nat) (n : Node) (i : Block) :=
  j < N ∧ ∃ r ∈ p j, r.n = n ∧ placed j r = i

private noncomputable def chooseRow (p : Tape) (N j : Nat) (n : Node) (i : Block) : Row := by
  classical
  exact if h : Used p N j n i then Classical.choose h.2 else ⟨n,0,0,0,0,0⟩

private theorem chosen {n : Node} {i : Block} (h : Used p N j n i) :
    chooseRow p N j n i ∈ p j ∧ (chooseRow p N j n i).n = n ∧ placed j (chooseRow p N j n i) = i := by
  unfold chooseRow
  rw [dite_eq_left h]
  exact Classical.choose_spec h.2

-- The witness is an actual Run, with a single global log. There is no
-- hypothesis that the sum of feasible stage budgets can be realized.
theorem stitch (ok : Certified p N B) : ∃ s : Run N B, s.log = merged p N := by
  refine ⟨{has := Used p N
           index := fun h => h.1
           valid := ?_, use := ?_, link := ?_, sink := ?_
           addr := fun j n i t => absAddr j (chooseRow p N j n i) t
           fit := ?_, apart := ?_, log := merged p N, paid := ?_},rfl⟩
  · rintro j n i ⟨hj,r,m,rfl,rfl⟩
    have h := (localValid (ok j hj) m).1
    exact Nat.add_le_add_left h _
  · rintro j n i l ⟨hj,r,m,rfl,rfl⟩ mem
    obtain ⟨q,mq,e,a,b⟩ := (localValid (ok j hj) m).2.2 l mem
    exact ⟨_,⟨hj,q,mq,e,rfl⟩,Nat.add_lt_add_left a _,Nat.add_le_add_left b _⟩
  · rintro j i ⟨hj,r,m,e,rfl⟩
    have h := Nat.lt_of_succ_lt hj
    obtain ⟨q,mq,e'⟩ := localOut (ok j h)
    have edge := connected (ports (ok j h).1 mq) (ports (ok _ hj).1 m) e' e j
    exact ⟨_,⟨h,q,mq,e',rfl⟩,edge.1⟩
  · intro pos
    have h : N-1 < N := by omega
    obtain ⟨r,m,e⟩ := localOut (ok (N-1) h)
    exact ⟨_,h,r,m,e,rfl⟩
  · intro j n i t h _
    obtain ⟨m,e,_⟩ := chosen h
    have bd := (localValid (ok j h.1) m).2.1 (t-80*j)
    rw [e] at bd
    have w : 0 < width n := by
      cases n with
      | core st k => cases st <;> cases k <;> decide
      | tip | out => exact Nat.zero_lt_succ _
    unfold absAddr
    omega
  · intro j k n l i v t a b diff x y
    obtain ⟨m,e,id⟩ := chosen a
    obtain ⟨m',e',id'⟩ := chosen b
    rw [←id] at x
    rw [←id'] at y
    have ne : j ≠ k ∨ chooseRow p N j n i ≠ chooseRow p N k l v := by
      by_cases eq : j = k
      · subst k
        right
        intro same
        rw [same] at e id
        exact (diff.resolve_left (fun q => q rfl)).elim (fun q => q (e.symm.trans e'))
          (fun q => q (id.symm.trans id'))
      · exact .inl eq
    have sep := globalApart ok a.1 b.1 m m' ne x y
    rw [e,e'] at sep
    exact sep
  · intro j n i t h a b diff
    obtain ⟨m,e,id⟩ := chosen h
    let r := chooseRow p N j n i
    rw [←id] at a b
    change During (placed j r) t at a
    change During (placed j r) (t+1) at b
    change absAddr j r t ≠ absAddr j r (t+1) at diff
    have d : t = 80*j+r.cut := by
      simp only [During,placed] at a b
      unfold absAddr Row.atTime at diff
      split at diff <;> split at diff <;> first | contradiction | omega
    have lt : r.cut < r.last := by simp only [During,placed] at b; omega
    refine ⟨⟨r.n,80*j+r.cut⟩,mergedMem h.1 ?_,e,d.symm⟩
    exact List.mem_map.mpr ⟨⟨r.n,r.cut⟩,List.mem_flatMap.mpr ⟨r,m,by simp [Row.events,lt]⟩,rfl⟩

end River
#print axioms River.onClock
#print axioms River.noCollision
#print axioms River.globalApart
#print axioms River.connected
#print axioms River.stitch
