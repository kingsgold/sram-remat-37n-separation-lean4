import Init

/- Relative to a single pinned prefix. Widths are multiples of u; starts
   are arbitrary naturals. No alignment, symmetry or temporal order assumed. -/
namespace Gap

def Sep (x w y v : Nat) : Prop := x + w ≤ y ∨ y + v ≤ x

def Fits (u C h a p b d e f g : Nat) : Prop :=
  h + 3*u ≤ C ∧ a + u ≤ C ∧ p + 2*u ≤ C ∧ b + u ≤ C ∧
  d + u ≤ C ∧ e + 2*u ≤ C ∧ f + u ≤ C ∧ g + 3*u ≤ C ∧
  Sep h (3*u) a u ∧
  Sep a u p (2*u) ∧ Sep a u b u ∧ Sep p (2*u) b u ∧
  Sep a u d u ∧
  Sep b u d u ∧ Sep b u e (2*u) ∧ Sep d u e (2*u) ∧
  Sep b u f u ∧ Sep e (2*u) f u ∧ Sep f u g (3*u)

-- A coexisting triple-width allocation pins a unit block to an outer band.
private theorem edge {u C x t : Nat} (cap : C < 5*u) (xt : Sep t (3*u) x u)
    (bound : t + 3*u ≤ C) : x < u ∨ 3*u ≤ x := by
  unfold Sep at xt
  omega

-- Replacing D by F while B and E stay put preserves the outer band.
private theorem transfer {u C b d e f : Nat} (cap : C < 5*u)
    (bc : b + u ≤ C) (ec : e + 2*u ≤ C) (fc : f + u ≤ C)
    (bd : Sep b u d u) (be : Sep b u e (2*u)) (de : Sep d u e (2*u))
    (bf : Sep b u f u) (ef : Sep e (2*u) f u)
    (outer : f < u ∨ 3*u ≤ f) : d < u ∨ 3*u ≤ d := by
  unfold Sep at *
  omega

-- The two double-width complements make the interior block B choose
-- the same half as each of the two opposite outer blocks A,D.
private theorem parity {u C a p b d e : Nat} (cap : C < 5*u)
    (ac : a + u ≤ C) (pc : p + 2*u ≤ C) (bc : b + u ≤ C)
    (dc : d + u ≤ C) (ec : e + 2*u ≤ C)
    (ap : Sep a u p (2*u)) (ab : Sep a u b u) (pb : Sep p (2*u) b u)
    (ad : Sep a u d u) (bd : Sep b u d u) (be : Sep b u e (2*u)) (de : Sep d u e (2*u))
    (ha : a < u ∨ 3*u ≤ a) (hd : d < u ∨ 3*u ≤ d) : False := by
  unfold Sep at *
  omega

theorem lower {u C h a p b d e f g : Nat} (fit : Fits u C h a p b d e f g) : 5*u ≤ C := by
  rcases fit with ⟨hc, ac, pc, bc, dc, ec, fc, gc, ha, ap, ab, pb, ad, bd, be, de, bf, ef, fg⟩
  apply Nat.le_of_not_gt
  intro cap
  have outerA := edge cap ha hc
  have outerF := edge (x := f) cap (Or.symm fg) gc
  have outerD := transfer cap bc ec fc bd be de bf ef outerF
  exact parity cap ac pc bc dc ec ap ab pb ad bd be de outerA outerD

theorem upper (u : Nat) : Fits u (5*u) 0 (3*u) 0 (2*u) 0 (3*u) 0 u := by
  unfold Fits Sep
  repeat' apply And.intro
  all_goals omega

theorem exact_gap (u : Nat) (positive : 0 < u) :
    4*u < 5*u ∧ (∃ h a p b d e f g, Fits u (5*u) h a p b d e f g) ∧
    ∀ C h a p b d e f g, Fits u C h a p b d e f g → 5*u ≤ C := by
  exact ⟨by omega, ⟨_, _, _, _, _, _, _, _, upper u⟩, fun _ _ _ _ _ _ _ _ _ => lower⟩

/- Projection of a run onto values read along the sink ancestry. No fixed
   ordering between the two arms, no presumption that a or b is kept.
   Times are inclusive run indices (both operands and results resident). -/
structure Block where
  born : Nat
  last : Nat
  pos : Nat

def Reads (consumer operand : Block) : Prop :=
  operand.born < consumer.born ∧ consumer.born ≤ operand.last

def OneCopy (i j : Block) : Prop := i = j ∨ i.last < j.born ∨ j.last < i.born

def Conflict (i : Block) (w : Nat) (j : Block) (v : Nat) : Prop :=
  i.born ≤ j.last → j.born ≤ i.last → Sep i.pos w j.pos v

private theorem three {x y z w v t C : Nat}
    (xc : x+w ≤ C) (yc : y+v ≤ C) (zc : z+t ≤ C)
    (xy : Sep x w y v) (xz : Sep x w z t) (yz : Sep y v z t) : w+v+t ≤ C := by
  unfold Sep at *
  omega

-- a,a' feed b,d; b,b' feed e,f. p' is the double-width input of b'.
-- The same h is the parent of every a; the same e goes to f.
theorem run_lower {u C : Nat} {h a a' p p' b b' d e f g : Block}
    (hc : h.pos+3*u ≤ C) (ac : a.pos+u ≤ C) (ac' : a'.pos+u ≤ C)
    (pc : p.pos+2*u ≤ C) (pc' : p'.pos+2*u ≤ C) (bc : b.pos+u ≤ C)
    (bc' : b'.pos+u ≤ C) (dc : d.pos+u ≤ C) (ec : e.pos+2*u ≤ C)
    (fc : f.pos+u ≤ C) (gc : g.pos+3*u ≤ C)
    (singleA : OneCopy a a') (singleB : OneCopy b b')
    (ra : Reads a h) (ra' : Reads a' h) (rb : Reads b a) (rbp : Reads b p)
    (rbp' : Reads b' p') (rd : Reads d a') (reb : Reads e b) (red : Reads e d)
    (rfb : Reads f b') (rfe : Reads f e) (rg : Reads g f) (gend : g.born ≤ g.last)
    (ha : Conflict h (3*u) a u) (ha' : Conflict h (3*u) a' u)
    (hb : Conflict h (3*u) b u) (hd : Conflict h (3*u) d u)
    (ap : Conflict a u p (2*u)) (ab : Conflict a u b u) (pb : Conflict p (2*u) b u)
    (ad : Conflict a' u d u) (bd : Conflict b u d u) (be : Conflict b u e (2*u))
    (de : Conflict d u e (2*u)) (bf : Conflict b' u f u) (ef : Conflict e (2*u) f u)
    (fg : Conflict f u g (3*u)) (ep' : Conflict e (2*u) p' (2*u))
    (eb' : Conflict e (2*u) b' u) (pb' : Conflict p' (2*u) b' u) : 5*u ≤ C := by
  unfold Reads at *
  unfold Conflict at *
  have sepHA := ha (by omega) (by omega)
  have sepAB := ab (by omega) (by omega)
  have sepAD := ad (by omega) (by omega)
  rcases singleA with eq | earlier | later
  · subst a'
    rcases singleB with eq | fresh | stale
    · subst b'
      exact lower (h := h.pos) (a := a.pos) (p := p.pos) (b := b.pos)
        (d := d.pos) (e := e.pos) (f := f.pos) (g := g.pos)
        ⟨hc, ac, pc, bc, dc, ec, fc, gc, sepHA, ap (by omega) (by omega), sepAB,
         pb (by omega) (by omega), sepAD, bd (by omega) (by omega), be (by omega) (by omega),
         de (by omega) (by omega), bf (by omega) (by omega), ef (by omega) (by omega),
         fg (by omega) (by omega)⟩
    · have big := three ec pc' bc' (ep' (by omega) (by omega)) (eb' (by omega) (by omega))
        (pb' (by omega) (by omega))
      omega
    · omega
  · have big := three hc ac bc sepHA (hb (by omega) (by omega)) sepAB
    omega
  · have big := three hc ac' dc (ha' (by omega) (by omega)) (hd (by omega) (by omega)) sepAD
    omega

/- Flooring starts is safe only because lengths have a common unit.
   The source and target addresses are ordered natural numbers, not residues. -/
theorem round_down {x y k u : Nat} (hu : 0 < u) (h : x + k*u ≤ y) :
    x / u + k ≤ y / u := by
  apply (Nat.le_div_iff_mul_le hu).mpr
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self x u) _) h

-- Compress out a resident interval [q,q+w). Widths need not be page multiples.
def closeHole (q w x : Nat) := if x < q + w then x else x - w

theorem remove_resident {q w x m y n B : Nat}
    (pin : q+w ≤ B) (xc : x+m ≤ B) (yc : y+n ≤ B)
    (xp : Sep x m q w) (yp : Sep y n q w) (apart : Sep x m y n) :
    closeHole q w x + m ≤ B-w ∧ closeHole q w y + n ≤ B-w ∧
    Sep (closeHole q w x) m (closeHole q w y) n := by
  unfold closeHole Sep at *
  split <;> split <;> omega

end Gap

#print axioms Gap.round_down
#print axioms Gap.remove_resident
#print axioms Gap.run_lower
#print axioms Gap.lower
#print axioms Gap.upper
#print axioms Gap.exact_gap
