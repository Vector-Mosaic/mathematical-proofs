import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# An integral relation between two complex numbers

Work in the simple field K = ℚ(z) and its subring R = ℤ[z]. Since K is
the fraction field of R, the algebraicity of x over K gives a nonzero
polynomial in R[X] annihilating x. Lift each coefficient to ℤ[X], swap
the variables, and remove the largest power of the outer variable.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Polynomial IntermediateField
open scoped Classical nonZeroDivisors

private theorem eval₂_swap (F : Polynomial (Polynomial ℤ)) (x z : ℂ) :
    (Bivariate.swap F).eval₂ (aeval x).toRingHom z = F.eval₂ (aeval z).toRingHom x := by
  have hs : (eval₂RingHom (aeval (R := ℤ) x).toRingHom z).comp Bivariate.swap.toRingHom =
      eval₂RingHom (aeval (R := ℤ) z).toRingHom x := by
    apply Polynomial.ringHom_ext
    · intro f
      change (Bivariate.swap (C f)).eval₂ (aeval x).toRingHom z =
        (C f).eval₂ (aeval z).toRingHom x
      rw [Bivariate.swap_C, eval₂_map, eval₂_C,
        RingHom.ext_int ((aeval (R := ℤ) x).toRingHom.comp C) (algebraMap ℤ ℂ)]
      exact (aeval_def z f).symm
    · change (Bivariate.swap (X : Polynomial (Polynomial ℤ))).eval₂ (aeval x).toRingHom z =
        (X : Polynomial (Polynomial ℤ)).eval₂ (aeval z).toRingHom x
      rw [Bivariate.swap_Y, eval₂_C, eval₂_X]
      exact aeval_X x
  exact DFunLike.congr_fun hs F

private theorem relation_of_poly {x z : ℂ} (hz : z ≠ 0)
    (G : Polynomial (Polynomial ℤ)) (hG : G ≠ 0) (he : G.eval₂ (aeval z).toRingHom x = 0) :
    ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom z = 0 := by
  have h := (eval₂_swap G x z).trans he
  obtain ⟨F, hF, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Bivariate.swap G) (by simpa using hG) 0
  simp only [map_zero, sub_zero] at hF hnd
  refine ⟨F, mt X_dvd_iff.mpr hnd, ?_⟩
  rw [hF, eval₂_mul, eval₂_pow, eval₂_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)

/-- The constant coefficient in the outer variable is a nonzero polynomial
in the inner variable. Its value at x may vanish. -/
theorem relation {x z : ℂ} (hz : z ≠ 0)
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) x) :
    ∃ F : Polynomial (Polynomial ℤ), F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom z = 0 := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let t : K := AdjoinSimple.gen ℚ z
  have ht : IntermediateField.adjoin ℚ ({t} : Set K) = ⊤ := by
    apply IntermediateField.map_injective K.val
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    change K = IntermediateField.map K.val ⊤
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, by simp, rfl⟩
    · rintro ⟨u, _, rfl⟩
      exact u.property
  let R := Algebra.adjoin ℤ ({t} : Set K)
  let _ : Algebra R ℂ := ((algebraMap K ℂ).comp (algebraMap R K)).toAlgebra
  have htower : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hfrac : IsFractionRing R K :=
    TauCeti.IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top ht
  have halg : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  change IsAlgebraic K x at ha
  obtain ⟨f, hf, he⟩ := @IsAlgebraic.restrictScalars R K ℂ _ _ _ _ _ _ htower _ halg _ ha
  let φ : ℤ[X] →ₐ[ℤ] R := (aeval t).codRestrict R (fun _ => aeval_mem_adjoin_singleton ℤ t)
  have hs : Function.Surjective φ := by
    intro r
    have hr := r.property
    change (r : K) ∈ Algebra.adjoin ℤ ({t} : Set K) at hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨p, hp⟩ := hr
    exact ⟨p, Subtype.ext hp⟩
  obtain ⟨G, hG⟩ := Polynomial.map_surjective φ.toRingHom hs f
  have hG0 : G ≠ 0 := fun h => hf (hG.symm.trans (by rw [h, Polynomial.map_zero]))
  have hφ : (algebraMap R ℂ).comp φ.toRingHom = (aeval z).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro n
      exact DFunLike.congr_fun (RingHom.ext_int
        (((algebraMap R ℂ).comp φ.toRingHom).comp C) ((aeval z).toRingHom.comp C)) n
    · change algebraMap K ℂ (aeval t (X : ℤ[X])) = aeval z (X : ℤ[X])
      rw [aeval_X, aeval_X]
      rfl
  apply relation_of_poly hz G hG0
  rw [← hG, aeval_def, eval₂_map, hφ] at he
  exact he

#print axioms relation

end PrimeTwists.Hecke
