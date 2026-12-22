import Mathlib

/-!
# Counting simultaneous bad reductions with monic projection equations

An injective change of coordinates separates a base label y from k dependent
coordinates in [a,a+W).  Given y, projection supplies one monic polynomial
f y i in each dependent coordinate.  Reduction into the closed locus forces
all k equations to vanish modulo a common prime p.  Additional equations
can only decrease the count.

The argument is finite.  For p > W a single nonzero evaluation restricts
the choice of p to a bounded list.  For p ≤ W each residue root has at
most W/p + 1 lifts.  The geometric construction of the coordinate change
and the equations is separate.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {W p k L D : ℕ}

/-- Distinct prime divisors larger than the side length. -/
def largeDivisors (W n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (W < ·)

theorem largeDivisors_bound (hW : 2 ≤ W) {n : ℕ} (hn : n ≤ W ^ L) :
    (largeDivisors W n).card ≤ L := by
  by_cases h : n = 0
  · simp [largeDivisors, h]
  let P := largeDivisors W n
  apply (Nat.pow_le_pow_iff_right (show 1 < W from hW)).mp
  calc
    W ^ P.card = ∏ _i ∈ P, W := by simp
    _ ≤ ∏ i ∈ P, i := prod_le_prod (fun _ hi => (mem_filter.mp hi).2.le)
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero h)
      ((prod_dvd_prod_of_subset P n.primeFactors id (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n))
    _ ≤ W ^ L := hn

/-- Offsets in the translated integer interval where a residue equation holds. -/
def offsets (W : ℕ) (a : ℤ) (f : ℤ[X]) (p : ℕ) : Finset ℕ :=
  (range W).filter fun z => p ∣ (f.eval (a + z)).natAbs

theorem offsets_bound (a : ℤ) (f : ℤ[X]) (hm : f.Monic) (hp : p.Prime) :
    (offsets W a f p).card ≤ (W / p + 1) * f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let R := (f.map φ).roots.toFinset
  have hR : R.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree f)
  let g : ℕ → ℕ × ZMod p := fun z => (z / p, φ (a + z))
  have hg : Set.MapsTo g (offsets W a f p) ↑(range (W / p+1) ×ˢ R : Finset (ℕ × ZMod p)) := by
    intro z hz
    obtain ⟨hz, hdiv⟩ := mem_filter.mp hz
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hz).le)), ?_⟩
    change φ (a + z) ∈ (f.map φ).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots (hm.map φ).ne_zero, IsRoot.def, eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hdiv)
  have hinj : Set.InjOn g (offsets W a f p) := by
    intro z _ t _ h
    have hd : z / p = t / p := congrArg Prod.fst h
    have hcast : φ (a + z) = φ (a + t) := congrArg Prod.snd h
    rw [map_add, map_add, map_natCast, map_natCast, add_right_inj] at hcast
    have hr : z % p = t % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have ht := Nat.div_add_mod t p
    rw [← hd, ← hr, Nat.div_add_mod] at ht
    exact ht
  refine (card_le_card_of_injOn g hg hinj).trans ?_
  rw [card_product, card_range]
  exact Nat.mul_le_mul_left _ hR

def residueBox (W : ℕ) (a : ℤ) (f : Fin k → ℤ[X]) (p : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => offsets W a (f i) p

theorem residueBox_bound (a : ℤ) (f : Fin k → ℤ[X]) (hm : ∀ i, (f i).Monic)
    (hd : ∀ i, (f i).natDegree ≤ D) (hp : p.Prime) :
    (residueBox W a f p).card ≤ ((W / p + 1) * D)^k := by
  unfold residueBox
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin k, (W / p + 1) * D :=
      prod_le_prod fun i _ =>
        (offsets_bound a (f i) (hm i) hp).trans (Nat.mul_le_mul_left _ (hd i))
    _ = _ := by simp

/-- At fixed base, the exactly vanishing equations give a finite box too. -/
def exactBox (W : ℕ) (a : ℤ) (f : Fin k → ℤ[X]) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun i => (range W).filter fun z => (f i).eval (a + z) = 0

theorem exactBox_bound (a : ℤ) (f : Fin k → ℤ[X]) (hm : ∀ i, (f i).Monic)
    (hd : ∀ i, (f i).natDegree ≤ D) : (exactBox W a f).card ≤ D^k := by
  unfold exactBox
  rw [Fintype.card_piFinset]
  refine le_trans (b := ∏ _i : Fin k, D) (prod_le_prod ?_) (by simp)
  intro i _
  let g : ℕ → ℤ := fun z => a + z
  apply le_trans (b := (f i).roots.toFinset.card)
  · apply card_le_card_of_injOn g
    · intro z hz
      exact Multiset.mem_toFinset.mpr ((mem_roots (hm i).ne_zero).mpr (mem_filter.mp hz).2)
    · intro x _ y _ he
      simpa [g] using he
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd i))

/-- The union remembers the prime. Duplicates from different witnessing
    coordinates can only lower the count. -/
def nonexact (W : ℕ) (a : ℤ) (f : Fin k → ℤ[X]) :
    Finset ((Fin k → ℕ) × ℕ) :=
  univ.biUnion fun i =>
    (range W).biUnion fun z =>
      (largeDivisors W ((f i).eval (a + z)).natAbs).biUnion fun p =>
        (residueBox W a f p) ×ˢ {p}

lemma nonexact_bound (a : ℤ) (f : Fin k → ℤ[X]) (hW : 2 ≤ W)
    (hm : ∀ i, (f i).Monic) (hd : ∀ i, (f i).natDegree ≤ D)
    (hsize : ∀ i, ∀ z ∈ range W, ((f i).eval (a+z)).natAbs ≤ W^L) :
    (nonexact W a f).card ≤ k * W * L * D^k := by
  unfold nonexact
  rw [mul_assoc, mul_assoc]
  conv_rhs => lhs; rw [← Fintype.card_fin k, ← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  conv_rhs => lhs; rw [← card_range W]
  apply card_biUnion_le_card_mul
  intro z hz
  refine (card_biUnion_le_card_mul _ _ (D^k) ?_).trans
    (Nat.mul_le_mul_right _ (largeDivisors_bound hW (hsize i z hz)))
  intro p hp
  obtain ⟨hp, hpW⟩ := mem_filter.mp hp
  have h := residueBox_bound (W := W) a f hm hd (Nat.mem_primeFactors.mp hp).1
  simpa [card_product, Nat.div_eq_of_lt hpW] using h

lemma mem_nonexact {a : ℤ} {f : Fin k → ℤ[X]} {z : Fin k → ℕ}
    (hz : ∀ i, z i < W) (hp : p.Prime) (hpW : W < p)
    (hdiv : ∀ i, p ∣ ((f i).eval (a+z i)).natAbs)
    (hne : ∃ i, (f i).eval (a+z i) ≠ 0) :
    (z,p) ∈ nonexact W a f := by
  obtain ⟨i, hi⟩ := hne
  refine mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨z i, mem_range.mpr (hz i),
    mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp, hdiv i, Int.natAbs_ne_zero.mpr hi⟩, hpW⟩,
      mem_product.mpr ⟨?_, mem_singleton_self _⟩⟩⟩⟩
  exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_range.mpr (hz j), hdiv j⟩

/-- No point on the common exact zero set of the projection equations is
    counted here. Off that set the estimate even counts prime incidences. -/
theorem largePairs {ι : Type*} (Y : Finset ι) (a : ℤ) (f : ι → Fin k → ℤ[X])
    (hW : 2 ≤ W) (hm : ∀ y ∈ Y, ∀ i, (f y i).Monic)
    (hd : ∀ y ∈ Y, ∀ i, (f y i).natDegree ≤ D)
    (hsize : ∀ y ∈ Y, ∀ i, ∀ z ∈ range W, ((f y i).eval (a+z)).natAbs ≤ W^L)
    (s : Finset (ι × (Fin k → ℕ) × ℕ))
    (hs : ∀ q ∈ s, q.1 ∈ Y ∧ (∀ i, q.2.1 i < W) ∧ q.2.2.Prime ∧ W < q.2.2 ∧
      (∀ i, q.2.2 ∣ ((f q.1 i).eval (a+q.2.1 i)).natAbs) ∧
      ∃ i, (f q.1 i).eval (a+q.2.1 i) ≠ 0) :
    s.card ≤ Y.card * (k * W * L * D^k) := by
  rw [Nat.mul_comm Y.card]
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun q hq => (hs q hq).1) _ ?_
  intro y hy
  refine le_trans (b := (nonexact W a (f y)).card) ?_
    (nonexact_bound a (f y) hW (hm y hy) (hd y hy) (hsize y hy))
  apply card_le_card_of_injOn Prod.snd
  · intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    obtain ⟨_, hz, hp, hpW, hdiv, hne⟩ := hs q hq
    rw [← he]
    exact mem_nonexact hz hp hpW hdiv hne
  · intro q hq r hr he
    exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm) he

end TwoMarked.GeometricSieve
