import ECMassForm

/-!
# Positivity of the real degree form

Integer positivity gives a positive determinant already over the integers.
Clearing denominators and then using density gives real semidefiniteness.
-/

namespace PrimeTwists.Elliptic.Mass

open Matrix

variable {d : ℕ}

private theorem nonnegative_rat (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.PosDef)
    (q : Fin d → ℚ) :
    0 ≤ (fun i => (q i : ℝ)) ⬝ᵥ (realGram A *ᵥ fun i => (q i : ℝ)) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose z hz using hb
  let x : Fin d → ℝ := fun i => q i
  have hcast : (Int.castRingHom ℝ) ∘ z = (b.val : ℝ) • x := by
    funext i
    have hi : (z i : ℚ) = b.val • q i := hz i
    rw [zsmul_eq_mul] at hi
    change (z i : ℝ) = (b.val : ℝ) * (q i : ℝ)
    exact_mod_cast hi
  have h₀ : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg z
  have h : 0 ≤ Int.castRingHom ℝ (z ⬝ᵥ (A *ᵥ z)) := by
    change 0 ≤ ((z ⬝ᵥ (A *ᵥ z) : ℤ) : ℝ)
    exact_mod_cast h₀
  have hmul : (Int.castRingHom ℝ) ∘ (A *ᵥ z) =
      realGram A *ᵥ ((Int.castRingHom ℝ) ∘ z) :=
    funext ((Int.castRingHom ℝ).map_mulVec A z)
  rw [RingHom.map_dotProduct, hmul, hcast, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h
  have hb₀ : (b.val : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property)
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero hb₀)

/-- Strict positivity on nonzero integral vectors of a symmetric integer
matrix implies positive definiteness of its real extension. -/
theorem positive (A : Matrix (Fin d) (Fin d) ℤ) (hs : A.IsSymm)
    (hp : ∀ x : Fin d → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : (realGram A).PosDef := by
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hs) ?_
    intro x hx
    simpa only [star_trivial] using hp x hx
  have hdense : DenseRange (fun q : Fin d → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin d => fun r : ℚ => (r : ℝ)) fun _ => Rat.denseRange_cast
  have hsemi : (realGram A).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hs.map _)) ?_
    intro x
    rw [star_trivial]
    refine hdense.induction_on (p := fun y => 0 ≤ y ⬝ᵥ (realGram A *ᵥ y)) x ?_
      (nonnegative_rat A hA)
    exact isClosed_le continuous_const
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
  apply hsemi.posDef_iff_det_ne_zero.mpr
  rw [show realGram A = (Int.castRingHom ℝ).mapMatrix A from rfl, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hA.det_pos.ne'

#print axioms positive

end PrimeTwists.Elliptic.Mass
