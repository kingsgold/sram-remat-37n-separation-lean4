import Accounting

namespace Diamond
open Gap Gap.Unbounded Gap.Unbounded.Op Stage Node Class

-- Sum a finite co-resident set using only bounds and pairwise separation.
private theorem pack {α : Type} {C : Nat} (pos w : α → Nat) (xs : List α)
    (cap : ∀ x ∈ xs, pos x+w x ≤ C)
    (dis : xs.Pairwise (fun x y => Gap.Sep (pos x) (w x) (pos y) (w y))) :
    (xs.map w).sum ≤ C := by
  induction xs generalizing C pos with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at cap
    simp only [List.pairwise_cons] at dis
    have outside {b} (mb : b ∈ xs) : Gap.Sep (pos b) (w b) (pos a) (w a) := Or.symm (dis.1 b mb)
    have bc : ∀ b ∈ xs, closeHole (pos a) (w a) (pos b)+w b ≤ C-w a := by
      intro b mb
      have bd := cap.2 b mb
      have sep := outside mb
      unfold Gap.Sep at sep
      unfold closeHole
      split <;> omega
    have reduced := ih (fun b => closeHole (pos a) (w a) (pos b)) bc
      (dis.2.imp_of_mem (fun {b c} mb mc sep =>
        (remove_resident cap.1 (cap.2 b mb) (cap.2 c mc) (outside mb) (outside mc) sep).2.2))
    simp only [List.map_cons,List.sum_cons]
    omega

variable {C : Nat} {s : Exec C} {t stop : Nat} {j i : Stage} {h a z o : Block}

structure Cell (s : Exec C) (t : Nat) where
  n : Node
  b : Block
  ok : s.has n b
  live : During b t

abbrev Cell.w (x : Cell s t) := width x.n

theorem peak (xs : List (Cell s t)) (distinct : xs.Pairwise (fun x y => x.n ≠ y.n)) :
    (xs.map Cell.w).sum ≤ C :=
  pack (fun x => s.addr x.n x.b t) Cell.w xs (fun x _ => s.bound x.ok x.live)
    (distinct.imp (fun {x y} ne => s.sep x.ok y.ok (.inl ne) x.live y.live))

def owner : Node → Option Stage
  | core j _ | tip j => some j
  | out => none

def PairAt.high (p : PairAt s i stop h a) : Cell s a.born :=
  ⟨_,_,p.hh,Nat.le_of_lt p.edge.1,p.edge.2⟩

def PairAt.low (p : PairAt s i stop h a) : Cell s a.born :=
  ⟨_,_,p.aa,Nat.le_refl _,s.valid p.aa⟩

-- One page if the final version already exists, a full core width if not.
structure Carrier (s : Exec C) (j : Stage) (z : Block) (p : Nat) where
  cell : Cell s p
  own : owner cell.n = some j
  short : 1 ≤ cell.w
  large : p < z.born → unit j ≤ cell.w

structure Terminal (s : Exec C) (j : Stage) (o z : Block) : Prop where
  hz : s.has (tip j) z
  final : Reads o z

theorem terminal (ho : s.has out o) (j : Stage) : ∃ z, Terminal s j o z := by
  obtain ⟨v,hv,r⟩ := finalRead ho j
  exact ⟨v,hv,r⟩

-- Cross the cut at p. Rebuilding the G used by the final tip entirely
-- after p would force another charge, even for different versions.
theorem carrier (q : Terminal s j o z) (one : count s.log j = 1) (tight : C < 5*unit j)
    (prior : ∃ b, s.has (tip j) b ∧ b.born < t) (time : t ≤ o.born) :
    Nonempty (Carrier s j z t) := by
  by_cases early : z.born ≤ t
  · exact ⟨⟨⟨_,_,q.hz,early,Nat.le_trans time q.final.2⟩,rfl,Nat.le_refl _,
        fun lt => False.elim ((Nat.not_le_of_lt lt) early)⟩⟩
  obtain ⟨b,hb,bt⟩ := prior
  obtain ⟨g,hg,edge⟩ := tipRead hb
  obtain ⟨e,m,c,_,et⟩ := windowHit tight (initial s j) hg (Nat.zero_le _)
  obtain ⟨f,hf,zf⟩ := tipRead q.hz
  have gt := edge.1
  have ze := zf.2
  obtain ⟨k,v,hv,live⟩ := carry (p := t) tight one ⟨e,m,c,by omega⟩ hf (by omega)
  refine ⟨⟨⟨_,_,hv,live⟩,rfl,?_,?_⟩⟩
  · change 1 ≤ size (unit j) k
    cases j <;> cases k <;> decide
  · change _ → unit j ≤ size (unit j) k
    intro _
    cases k <;> simp [size] <;> omega

-- A final tip present by A was already born before H: its generating G
-- cannot coexist with the H that A reads.
theorem beforeH (p : PairAt s i stop h a) (q : Terminal s j o z)
    (small : C < 3*unit i+3*unit j) (early : z.born ≤ a.born) : z.born < h.born := by
  apply Nat.lt_of_not_ge
  intro hz
  obtain ⟨g,hg,e⟩ := tipRead q.hz
  have hh : During h z.born := ⟨hz,Nat.le_trans early p.edge.2⟩
  have gg : During g z.born := ⟨Nat.le_of_lt e.1,e.2⟩
  have sep := s.sep p.hh hg (.inl (by simp)) hh gg
  have hc := s.bound p.hh hh
  have gc := s.bound hg gg
  simp only [width,size,Gap.Sep] at sep hc gc
  omega

private theorem diff {x y : Cell s t} (ne : owner x.n ≠ owner y.n) : x.n ≠ y.n :=
  fun e => ne (congrArg owner e)

private theorem peakOne (p : PairAt s i stop h a) (b : Carrier s j z a.born) (ne : i ≠ j) :
    4*unit i+b.cell.w ≤ C := by
  have hd : p.high.n ≠ b.cell.n := diff (by rw [b.own]; simp [PairAt.high,owner,ne])
  have ad : p.low.n ≠ b.cell.n := diff (by rw [b.own]; simp [PairAt.low,owner,ne])
  have ha : p.high.n ≠ p.low.n := by simp [PairAt.high,PairAt.low]
  have total := peak [p.high,p.low,b.cell] (by simp [hd,ad,ha])
  change 3*unit i+(unit i+(b.cell.w+0)) ≤ C at total
  omega

private theorem peakThree {x y : Block} (p : PairAt s s3 stop h a)
    (b : Carrier s s0 x a.born) (c : Carrier s s1 y a.born) (d : Carrier s s2 z a.born) :
    84+b.cell.w+c.cell.w+d.cell.w ≤ C := by
  have ha : p.high.n ≠ p.low.n := by simp [PairAt.high,PairAt.low]
  have high : owner p.high.n = some s3 := rfl
  have low : owner p.low.n = some s3 := rfl
  have total := peak [p.high,p.low,b.cell,c.cell,d.cell] (by
    simp [ha]
    repeat' apply And.intro
    all_goals apply diff
    repeat' first | rw [high] | rw [low] | rw [b.own] | rw [c.own] | rw [d.own]
    all_goals decide)
  change 63+(21+(b.cell.w+(c.cell.w+(d.cell.w+0)))) ≤ C at total
  omega

private theorem direct {b : Stage} (p : PairAt s i stop h a) (mem : tip b ∈ deps (core i H)) :
    ∃ v, s.has (tip b) v ∧ v.born < a.born := by
  obtain ⟨v,hv,edge⟩ := s.use p.hh mem
  exact ⟨v,hv,Nat.lt_trans edge.1 p.edge.1⟩

theorem forkEarly (p : PairAt s i o.born h a) (q : Terminal s s0 o z)
    (arm : i = s1 ∨ i = s2) (small : C < 5*unit i+1) (one : count s.log s0 = 1) :
    z.born < h.born := by
  have mem : tip s0 ∈ deps (core i H) := by rcases arm with rfl | rfl <;> decide
  have armWidth : unit i ≤ 23 := by rcases arm with rfl | rfl <;> decide
  have tight : C < 5*unit s0 := by simp [unit]; omega
  obtain ⟨b⟩ := carrier q one tight (direct p mem) p.cut
  have bd := peakOne p b (by rcases arm with rfl | rfl <;> decide)
  apply beforeH p q (by change C < 3*unit i+72; omega)
  apply Nat.le_of_not_gt
  intro late
  have l := b.large late
  change 24 ≤ _ at l
  omega

theorem joinEarly {x y : Block} (p : PairAt s s3 o.born h a)
    (u : Terminal s s0 o x) (v : Terminal s s1 o y) (w : Terminal s s2 o z)
    (small : C < 108) (n0 : count s.log s0 = 1) (n1 : count s.log s1 = 1)
    (n2 : count s.log s2 = 1) : x.born < h.born ∧ y.born < h.born ∧ z.born < h.born := by
  have r1 := direct (b := s1) p (by decide)
  have r2 := direct (b := s2) p (by decide)
  have r0 : ∃ b, s.has (tip s0) b ∧ b.born < a.born := by
    obtain ⟨b,hb,bt⟩ := r1
    obtain ⟨g,hg,e⟩ := tipRead hb
    obtain ⟨h',a',pair⟩ := anchored hg (by decide)
    obtain ⟨b',hb',bt'⟩ := direct (b := s0) pair (by decide)
    exact ⟨b',hb',Nat.lt_trans (Nat.lt_of_lt_of_le bt' pair.cut) (Nat.lt_trans e.1 bt)⟩
  obtain ⟨b⟩ := carrier u n0 (by simp [unit]; omega) r0 p.cut
  obtain ⟨c⟩ := carrier v n1 (by simp [unit]; omega) r1 p.cut
  obtain ⟨d⟩ := carrier w n2 (by simp [unit]; omega) r2 p.cut
  have total := peakThree p b c d
  have b1 := b.short
  have c1 := c.short
  have d1 := d.short
  refine ⟨beforeH p u (by simp [unit]; omega) ?_,beforeH p v (by simp [unit]; omega) ?_,
    beforeH p w (by simp [unit]; omega) ?_⟩
  · apply Nat.le_of_not_gt; intro late; have l := b.large late; change 24 ≤ _ at l; omega
  · apply Nat.le_of_not_gt; intro late; have l := c.large late; change 23 ≤ _ at l; omega
  · apply Nat.le_of_not_gt; intro late; have l := d.large late; change 22 ≤ _ at l; omega

end Diamond
#print axioms Diamond.peak
#print axioms Diamond.carrier
#print axioms Diamond.beforeH
#print axioms Diamond.forkEarly
#print axioms Diamond.joinEarly
