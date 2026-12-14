import PrimeTwists.DegreeWindow
import PrimeTwists.Orientations
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclic level ideals from local roots

An action of the integral generator on a cyclic quotient of order n is
specified by one root at each exact prime power dividing n. The Chinese
remainder theorem combines the roots without dividing by two.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Orientations

variable {n : ℕ}

private theorem prod_modulus (hn : n ≠ 0) : n = ∏ j, Level.modulus n j := by
  refine (Nat.prod_primeFactors_coe_pow_factorization hn).trans ?_
  symm
  apply Fintype.prod_equiv (Level.primes n)
  intro j
  rw [Level.modulus, Level.exponent]

private theorem pairwise_modulus (n : ℕ) :
    Pairwise (Function.onFun Nat.Coprime (Level.modulus n)) := by
  intro i j hij
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (Level.prime n i) (Level.prime n j)).mpr
  exact fun h => hij ((Level.primes n).injective (Subtype.ext h))

/-- CRT indexed by the level slots, including the empty product at level one. -/
def levelCRT (hn : n ≠ 0) : ZMod n ≃+* Level.Values n :=
  (ZMod.ringEquivCongr (prod_modulus hn)).trans
    (ZMod.prodEquivPi (Level.modulus n) (pairwise_modulus n))

theorem levelCRT_apply (hn : n ≠ 0) (x : ZMod n) (j : Level.Slot n) :
    levelCRT hn x j = (x.val : ZMod (Level.modulus n j)) := by
  let _ : NeZero n := ⟨hn⟩
  have hx := map_natCast (levelCRT hn) x.val
  rw [ZMod.natCast_zmod_val] at hx
  exact congrFun hx j

/-- Every compatible tuple gives a surjection of the integral quadratic
order onto the cyclic ring of order n with the prescribed action. -/
theorem level_map (hn : n ≠ 0) (c : ℤ) (l : Level.Values n) (hl : Level.Satisfies n c l) :
    ∃ f : CMOrder c →ₐ[ℤ] ZMod n, Function.Surjective f ∧ ∀ j : Level.Slot n,
      ((f QuadraticAlgebra.omega).val : ZMod (Level.modulus n j)) = l j := by
  obtain ⟨x, hx⟩ := (levelCRT hn).surjective l
  have hroot : x ^ 2 - x + c = 0 := by
    apply (levelCRT hn).injective
    rw [map_add, map_sub, map_pow, map_intCast, map_zero, hx]
    funext j
    exact hl j
  have hmul : x * x = (-c) • (1 : ZMod n) + (1 : ℤ) • x := by
    rw [one_smul, zsmul_eq_mul, Int.cast_neg, mul_one]
    linear_combination hroot
  let f : CMOrder c →ₐ[ℤ] ZMod n := QuadraticAlgebra.lift ⟨x, hmul⟩
  have homega : f QuadraticAlgebra.omega = x := by
    simp [f, QuadraticAlgebra.lift_apply_apply]
  refine ⟨f, ?_, ?_⟩
  · let _ : NeZero n := ⟨hn⟩
    intro y
    exact ⟨y.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  · intro j
    rw [homega, ← levelCRT_apply hn, hx]

/-- The action of the generator at the prime powers determines the map. -/
theorem level_map_unique (hn : n ≠ 0) {c : ℤ} {l : Level.Values n}
    {f g : CMOrder c →ₐ[ℤ] ZMod n}
    (hf : ∀ j : Level.Slot n, ((f QuadraticAlgebra.omega).val : ZMod (Level.modulus n j)) = l j)
    (hg : ∀ j : Level.Slot n, ((g QuadraticAlgebra.omega).val : ZMod (Level.modulus n j)) = l j) :
    f = g := by
  apply QuadraticAlgebra.algHom_ext
  apply (levelCRT hn).injective
  funext j
  rw [levelCRT_apply, levelCRT_apply, hf, hg]

/-- There is exactly one level ideal whose cyclic quotient realizes the
given roots of the integral generator. -/
theorem level_ideal (hn : n ≠ 0) (c : ℤ) (l : Level.Values n) (hl : Level.Satisfies n c l) :
    ∃! I : Ideal (CMOrder c), ∃ e : (CMOrder c ⧸ I) ≃ₐ[ℤ] ZMod n, ∀ j : Level.Slot n,
      ((e (Ideal.Quotient.mk I QuadraticAlgebra.omega)).val : ZMod (Level.modulus n j)) = l j := by
  obtain ⟨f, hsurj, hf⟩ := level_map hn c l hl
  refine ⟨RingHom.ker f, ⟨Ideal.quotientKerAlgEquivOfSurjective hsurj, hf⟩, ?_⟩
  rintro I ⟨e, he⟩
  let g := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ I)
  have hfg : f = g := level_map_unique hn hf he
  rw [hfg]
  ext x
  change x ∈ I ↔ e (Ideal.Quotient.mk I x) = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_eq_zero_iff e e.injective]

/-- A level ideal together with the property that its quotient is cyclic. -/
abbrev CyclicLevelIdeal (c : ℤ) (n : ℕ) :=
  {I : Ideal (CMOrder c) // Nonempty ((CMOrder c ⧸ I) ≃ₐ[ℤ] ZMod n)}

variable {c : ℤ}

/-- The local generator values extracted from a level ideal satisfy its
quadratic equation in each prime power quotient. -/
def levelLabels (hn : n ≠ 0) (I : CyclicLevelIdeal c n) :
    {l : Level.Values n // Level.Satisfies n c l} := by
  let f := I.property.some.toAlgHom.comp (Ideal.Quotient.mkₐ ℤ I.val)
  let x := f QuadraticAlgebra.omega
  refine ⟨levelCRT hn x, ?_⟩
  have hm : x * x = (-c) • (1 : ZMod n) + (1 : ℤ) • x :=
    (QuadraticAlgebra.lift.symm f).property
  rw [one_smul, zsmul_eq_mul, Int.cast_neg, mul_one] at hm
  have hx : x ^ 2 - x + c = 0 := by linear_combination hm
  have h := congrArg (levelCRT hn) hx
  rw [map_add, map_sub, map_pow, map_intCast, map_zero] at h
  intro j
  exact congrFun h j

/-- The values are independent of the isomorphism with the cyclic ring. -/
theorem levelLabels_apply (hn : n ≠ 0) (I : CyclicLevelIdeal c n)
    (e : (CMOrder c ⧸ I.val) ≃ₐ[ℤ] ZMod n) (j : Level.Slot n) :
    (levelLabels hn I).val j =
      ((e (Ideal.Quotient.mk I.val QuadraticAlgebra.omega)).val : ZMod (Level.modulus n j)) := by
  have he : I.property.some = e := by
    have h : I.property.some.symm.toRingEquiv = e.symm.toRingEquiv := Subsingleton.elim _ _
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun (congrArg RingEquiv.symm h) x
  rw [← he]
  exact levelCRT_apply hn _ _

/-- Thus every cyclic ideal occurs, and different tuples specify different ideals. -/
theorem levelLabels_bijective (hn : n ≠ 0) (c : ℤ) :
    Function.Bijective (levelLabels (c := c) hn) := by
  constructor
  · intro I J hij
    apply Subtype.ext
    apply (level_ideal hn c (levelLabels hn I).val (levelLabels hn I).property).unique
    · exact ⟨I.property.some, fun j => (levelLabels_apply hn I _ j).symm⟩
    · rw [hij]
      exact ⟨J.property.some, fun j => (levelLabels_apply hn J _ j).symm⟩
  · rintro ⟨l, hl⟩
    obtain ⟨I, ⟨e, he⟩, _⟩ := level_ideal hn c l hl
    refine ⟨⟨I, ⟨e⟩⟩, Subtype.ext ?_⟩
    funext j
    exact (levelLabels_apply hn ⟨I, ⟨e⟩⟩ e j).trans (he j)

#print axioms levelLabels_apply
#print axioms levelLabels_bijective
#print axioms levelCRT_apply
#print axioms level_map
#print axioms level_map_unique
#print axioms level_ideal

end PrimeTwists.Canonical
