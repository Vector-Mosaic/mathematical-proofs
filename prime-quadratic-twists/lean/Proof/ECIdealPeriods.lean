import ECReductions
import TCTorsion

/-!
# Complex periods of an imaginary quadratic ideal

The integral basis of a nonzero ideal spans the entire complex plane over
the reals, since the ideal contains a nonzero integer and its product
with a nonreal quadratic generator.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize

open Canonical Complex Module
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors

variable {F : Domain}

private theorem generator_im_ne_zero (f : 𝓞 F.K →+* ℂ) (h : NumberField.discr F.K < 0) :
    (f (2 * F.theta - 1)).im ≠ 0 := by
  have h₂ := NumberField.abs_discr_gt_two (K := F.K) (by rw [F.dim]; decide)
  rw [abs_of_neg h] at h₂
  have hneg : (1 - 4 * F.c : ℤ) < 0 := by unfold Domain.c; omega
  have hs : (f (2 * F.theta - 1)) ^ 2 = ((1 - 4 * F.c : ℤ) : ℂ) := by
    rw [← map_pow, F.theta_relation, map_intCast]
  intro him
  have hr := congrArg Complex.re hs
  rw [sq, mul_re, him, zero_mul, sub_zero, intCast_re] at hr
  exact (not_lt_of_ge (mul_self_nonneg _)) (hr.trans_lt (by exact_mod_cast hneg))

private theorem span_of_ideal (f : 𝓞 F.K →+* ℂ) (h : NumberField.discr F.K < 0)
    (I : F.A) (S : Submodule ℝ ℂ) (hS : ∀ a ∈ I.val, f a ∈ S) : ⊤ ≤ S := by
  let n : 𝓞 F.K := Ideal.absNorm I.val
  have hn : n ∈ I.val := Ideal.absNorm_mem _
  have hn₀ : f n ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  let t := 2 * F.theta - 1
  have ht : (f t).im ≠ 0 := generator_im_ne_zero (F := F) f h
  have hi : LinearIndependent ℝ ![f n, f (t * n)] := by
    rw [map_mul, LinearIndependent.pair_iff]
    intro a b hab
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul] at hab
    have he := (mul_eq_zero.mp hab).resolve_right hn₀
    have hb := congrArg Complex.im he
    simp only [add_im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, zero_add, zero_im] at hb
    have hbo := (mul_eq_zero.mp hb).resolve_right ht
    simp [hbo] at he
    exact ⟨he, hbo⟩
  rw [← hi.span_eq_top_of_card_eq_finrank (by simp), Matrix.range_cons_cons_empty]
  exact Submodule.span_le.mpr (Set.insert_subset (hS _ hn)
    (Set.singleton_subset_iff.mpr (hS _ (I.val.mul_mem_left t hn))))

private theorem basis_image (f : 𝓞 F.K →+* ℂ) (I : F.A) (b : Basis (Fin 2) ℤ I.val)
    (z : ℂ) :
    z ∈ Submodule.span ℤ {f (b 0), f (b 1)} ↔ ∃ a ∈ I.val, f a = z := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨_, (m • b 0 + n • b 1).property, ?_⟩
    rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      map_add, map_zsmul, map_zsmul]
  · rintro ⟨a, ha, rfl⟩
    let x : I.val := ⟨a, ha⟩
    refine ⟨b.repr x 0, b.repr x 1, ?_⟩
    have hx := congrArg (fun y : I.val => f y.val) (b.sum_repr x)
    rw [Fin.sum_univ_two] at hx
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_zsmul] using hx

/-- The image of a nonzero ideal under the given embedding is a period lattice. -/
theorem ideal_period (ι : F.K →ₐ[ℚ] ℂ) (h : NumberField.discr F.K < 0) (I : F.A) :
    ∃ L : PeriodPair, ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a ∈ I.val, ι (a : F.K) = z := by
  let f := ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)
  let B := finBasisOfFinrankEq ℤ (𝓞 F.K) ((NumberField.RingOfIntegers.rank F.K).trans F.dim)
  let b := Ideal.selfBasis B I.val (mem_nonZeroDivisors_iff_ne_zero.mp I.property)
  have hi : LinearIndependent ℝ ![f (b 0), f (b 1)] := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (by simp)
    rw [Matrix.range_cons_cons_empty]
    apply span_of_ideal (F := F) f h I
    intro a ha
    exact Submodule.span_le_restrictScalars ℤ ℝ _ ((basis_image f I b (f a)).mpr ⟨a, ha, rfl⟩)
  exact ⟨⟨_, _, hi⟩, basis_image f I b⟩

#print axioms ideal_period

end PrimeTwists.Elliptic.Specialize
