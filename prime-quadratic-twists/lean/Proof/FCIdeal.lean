import FCBase
import TauCeti.RingTheory.Ideal.Norm.Galois

/-!
# Conjugation on ideals of an imaginary quadratic field

Conjugating a chosen complex embedding gives the nonidentity field
automorphism. Its action on the ring of integers and on ideals therefore
accounts for the second factor in the Galois product formula.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Canonical NumberField
open scoped Classical NumberField nonZeroDivisors ComplexConjugate Pointwise

variable {F : Domain} (ι : F.K →ₐ[ℚ] ℂ) (h : NumberField.discr F.K < 0) (A : F.A)

local instance : Algebra.IsQuadraticExtension ℚ F.K := ⟨F.dim⟩

private theorem exists_barGal (h : NumberField.discr F.K < 0) :
    ∃ σ : Gal(F.K/ℚ), σ ≠ 1 ∧ ∀ x : F.K, ι (σ x) = star (ι x) := by
  let ι' := (Complex.conjAe.toRingEquiv.toRingHom.comp ι.toRingHom).toRatAlgHom
  obtain ⟨σ, hσ⟩ := ι.exists_comp_eq_of_normal ι'
  have hι (x : F.K) : ι (σ x) = star (ι x) := DFunLike.congr_fun hσ x
  refine ⟨σ, ?_, hι⟩
  intro he
  have hd := NumberField.abs_discr_gt_two (K := F.K) (by rw [F.dim]; decide)
  rw [abs_of_neg h] at hd
  have hn : (1 - 4 * F.c : ℤ) < 0 := by unfold Domain.c; omega
  let j : 𝓞 F.K →+* ℂ := ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)
  let z := j (2 * F.theta - 1)
  have hz : conj z = z := by
    exact (hι ((2 * F.theta - 1 : 𝓞 F.K) : F.K)).symm.trans (by rw [he]; rfl)
  have hs : z ^ 2 = ((1 - 4 * F.c : ℤ) : ℂ) := by
    rw [show z = _ from rfl, ← map_pow, F.theta_relation, map_intCast]
  have hr := congrArg Complex.re hs
  rw [pow_two, Complex.mul_re, Complex.conj_eq_iff_im.mp hz, Complex.intCast_re] at hr
  have hn' : ((1 - 4 * F.c : ℤ) : ℝ) < 0 := by exact_mod_cast hn
  nlinarith [sq_nonneg z.re]

/-- The integral action of complex conjugation for the given embedding. -/
def barAut (h : NumberField.discr F.K < 0) : 𝓞 F.K ≃+* 𝓞 F.K :=
  MulSemiringAction.toRingEquiv Gal(F.K/ℚ) (𝓞 F.K) (exists_barGal ι h).choose

theorem barAut_apply (x : 𝓞 F.K) :
    ι ((barAut ι h x : 𝓞 F.K) : F.K) = star (ι (x : F.K)) :=
  (exists_barGal ι h).choose_spec.2 _

theorem barAut_barAut (x : 𝓞 F.K) : barAut ι h (barAut ι h x) = x := by
  apply RingOfIntegers.coe_injective
  exact ι.injective ((barAut_apply ι h _).trans
    ((congrArg star (barAut_apply ι h x)).trans (star_star _)))

/-- Conjugate a nonzero integral ideal by the same automorphism. -/
def bar (h : NumberField.discr F.K < 0) (A : F.A) : F.A :=
  ⟨Ideal.map (barAut ι h) A.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Ideal.map_eq_bot_iff_of_injective (barAut ι h).injective).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp A.property))⟩

theorem bar_mem (x : 𝓞 F.K) :
    barAut ι h x ∈ (bar ι h A).val ↔ x ∈ A.val := by
  rw [bar, Ideal.mem_map_iff_of_surjective _ (barAut ι h).surjective]
  exact ⟨fun ⟨y, hy, he⟩ => (barAut ι h).injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- The full Galois product has just two factors. This works for
arbitrary integral ideals, including those supported at ramified primes. -/
theorem bar_mul : A.val * (bar ι h A).val =
    Ideal.span {(Ideal.absNorm A.val : 𝓞 F.K)} := by
  let σ := (exists_barGal ι h).choose
  have hn : (1 : Gal(F.K/ℚ)) ≠ σ := (exists_barGal ι h).choose_spec.1.symm
  have he : ({1, σ} : Finset Gal(F.K/ℚ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hn, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, F.dim]
  have hb : σ • A.val = (bar ι h A).val := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_coe (barAut ι h) _
  rw [← Ideal.prod_smul_eq_span_absNorm Gal(F.K/ℚ), ← he, Finset.prod_pair hn,
    one_smul, hb]

/-- Complex conjugation acts by inversion on ideal classes. -/
theorem bar_class : ClassGroup.mk0 (bar ι h A) = (ClassGroup.mk0 A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  apply (ClassGroup.mk0_eq_one_iff (A * bar ι h A).property).mpr
  exact ⟨(Ideal.absNorm A.val : 𝓞 F.K), bar_mul ι h A⟩

#print axioms barAut_apply
#print axioms barAut_barAut
#print axioms bar_mem
#print axioms bar_mul
#print axioms bar_class

end PrimeTwists.ModularMap
