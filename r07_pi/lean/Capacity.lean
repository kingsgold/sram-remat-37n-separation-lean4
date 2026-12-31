import Threshold

/- Capacity counts live logical bytes, including versions not being read.
   In this module no restriction is placed on where those bytes live. -/
namespace Scatter
open Gap Gap.Unbounded Diamond Diamond.Node Diamond.Stage

abbrev first (k : Op) := core s0 k
abbrev width0 (k : Op) := 64*width (first k)

variable {N B j t : Nat} {u : Run N B} {k l : Op} {i v : Block}

structure Live (u : Run N B) (j t : Nat) (k : Op) (i : Block) : Prop where
  has : u.has j (first k) i
  now : During i t

def footprint (u : Run N B) (j t : Nat) (k : Op) (i : Block) :=
  (List.range' 0 (width0 k)).map (u.loc j (first k) i t)

private theorem contained (h : Live u j t k i) :
    ∀ x ∈ footprint u j t k i, x ∈ List.range (B-64) := by
  intro x mem
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
  have lt : a < width0 k := by simp [List.mem_range'] at m; omega
  exact List.mem_range.mpr (u.fit h.has h.now lt)

private theorem apart (h : Live u j t k i) (g : Live u j t l v) (ne : k ≠ l ∨ i ≠ v) :
    ∀ x ∈ footprint u j t k i, ∀ y ∈ footprint u j t l v, x ≠ y := by
  intro x mx y my
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp mx
  obtain ⟨b,n,rfl⟩ := List.mem_map.mp my
  have ia : a < width0 k := by simp [List.mem_range'] at m; omega
  have ib : b < width0 l := by simp [List.mem_range'] at n; omega
  apply u.distinct h.has g.has h.now g.now ia ib
  rcases ne with e|e
  · exact .inr (.inl (by simp [first,e]))
  · exact .inr (.inr (.inl e))

private theorem unique (h : Live u j t k i) : (footprint u j t k i).Pairwise (· ≠ ·) := by
  unfold footprint
  rw [List.pairwise_map]
  have nodup := indices 0 (width0 k)
  apply List.Pairwise.imp_of_mem _ nodup
  intro a b m n ne
  have ia : a < width0 k := by simp [List.mem_range'] at m; omega
  have ib : b < width0 k := by simp [List.mem_range'] at n; omega
  exact u.distinct h.has h.has h.now h.now ia ib (.inr (.inr (.inr ne)))

private theorem count (xs : List Nat) (ok : xs.Pairwise (· ≠ ·))
    (sub : ∀ x ∈ xs, x ∈ List.range (B-64)) : xs.length ≤ B-64 := by
  simpa using chargeMany xs _ ok sub

private theorem join {xs ys : List Nat} (a : xs.Pairwise (· ≠ ·)) (b : ys.Pairwise (· ≠ ·))
    (ab : ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) : (xs++ys).Pairwise (· ≠ ·) :=
  List.pairwise_append.mpr ⟨a,b,ab⟩

theorem packThree {m : Op} {w : Block} (a : Live u j t k i) (b : Live u j t l v)
    (c : Live u j t m w) (ab : k ≠ l ∨ i ≠ v) (ac : k ≠ m ∨ i ≠ w) (bc : l ≠ m ∨ v ≠ w) :
    width0 k + width0 l + width0 m ≤ B-64 := by
  have all := join (join (unique a) (unique b) (apart a b ab)) (unique c) (by
    intro x h
    rcases List.mem_append.mp h with z|z
    · exact apart a c ac x z
    · exact apart b c bc x z)
  have size := count (B := B) _ all (by
    intro x h
    simp only [List.mem_append] at h
    rcases h with (z|z)|z
    · exact contained a x z
    · exact contained b x z
    · exact contained c x z)
  simpa [footprint,Nat.add_assoc] using size

-- Only the E, B, D, B' coincidence needs four independent versions.
theorem packFour {b c d e : Block} (a : Live u j t .E e) (p : Live u j t .B b)
    (q : Live u j t .D d) (r : Live u j t .B c) (ne : b ≠ c) : 7680 ≤ B-64 := by
  have ap := join (unique a) (unique p) (apart a p (.inl (by decide)))
  have qr := join (unique q) (unique r) (apart q r (.inl (by decide)))
  have all := join ap qr (by
    intro x h y g
    rcases List.mem_append.mp h with z|z <;> rcases List.mem_append.mp g with w|w
    · exact apart a q (.inl (by decide)) x z y w
    · exact apart a r (.inl (by decide)) x z y w
    · exact apart p q (.inl (by decide)) x z y w
    · exact apart p r (.inr ne) x z y w)
  have size := count (B := B) _ all (by
    intro x h
    simp only [List.mem_append] at h
    rcases h with (z|z)|(z|z)
    · exact contained a x z
    · exact contained p x z
    · exact contained q x z
    · exact contained r x z)
  simpa [footprint,width0,first,width,Gap.Unbounded.size,unit] using size

end Scatter
#print axioms Scatter.packThree
#print axioms Scatter.packFour
