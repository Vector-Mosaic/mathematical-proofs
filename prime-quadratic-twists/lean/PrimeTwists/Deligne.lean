module

public import PrimeTwists.Modular

@[expose] public section

/-!
# Deligne's weight-two theorem as an input to the prime transfer

We use arithmetic Frobenius and the characteristic polynomial over the
2-adic complex numbers. A compactness argument gives a simultaneous integral
basis, even though the valuation on these coefficients is not discrete.
-/

noncomputable section

namespace PrimeTwists

open ComplexAdic UpperHalfPlane HeckeRing.GL2 Polynomial
open scoped NumberField MatrixGroups

/-- Arithmetic Frobenius viewed on all finite Galois subextensions. -/
def IsArithmeticFrobenius (p : ℕ) (σ : GQ) : Prop :=
  ∀ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
    ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      IsArithFrobAt ℤ (σ.restrictNormal F) Q

/-- The Frobenius polynomial assertion of Deligne's theorem. The coefficients
are the Fourier coefficients and the nebentypus of a normalized newform.
The condition on σ includes all arithmetic Frobenius lifts at p. -/
def Deligne (ι : ℂ →+* ℂ_[2]) : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2),
    ∃ ρ : GQ →* GL (Fin 2) ℂ_[2], Continuous ρ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → ∀ σ : GQ, IsArithmeticFrobenius p σ →
        (ρ σ).val.charpoly =
          X ^ 2 - C (ι ((qExpansion 1 g.toCuspForm).coeff p)) * X +
            C (p * ι ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p))

namespace ComplexAdic

variable {G : Type*} [Group G] {d : ℕ}

private abbrev Square (d : ℕ) (K : Type) := Matrix (Fin d) (Fin d) K

/-- The j-th column can be any translate of any standard basis vector. -/
private def columns (ρ : G →* Square d B) (u : Fin d → G × Fin d) : Square d B :=
  Matrix.of fun i j => ρ (u j).1 i (u j).2

/-- Replace column i by column j of the product. The resulting determinant
recovers entry (i,j) of the second factor, up to the common determinant. -/
private theorem det_replace (P M : Square d B) (i j : Fin d) :
    (P.updateCol i ((P * M).col j)).det = M i j * P.det := by
  have h : (P * M).col j = fun k => ∑ t, M t j • P k t := by
    funext k
    simp [Matrix.mul_apply, mul_comm]
  rw [h, Matrix.det_updateCol_sum]
  rfl

private theorem replace_columns (ρ : G →* Square d B) (u : Fin d → G × Fin d)
    (g : G) (i j : Fin d) :
    (columns ρ u).updateCol i ((ρ g * columns ρ u).col j) =
      columns ρ (Function.update u i (g * (u j).1, (u j).2)) := by
  ext k t
  by_cases ht : t = i
  · subst t
    simp [columns, Matrix.mul_apply]
  · simp [columns, ht]

variable [TopologicalSpace G] [CompactSpace G]

/-- A basis maximizing the determinant norm on the compact family of all
translated columns makes every matrix integral by Cramer's rule. -/
private theorem integral_basis (ρ : G →* Square d B) (hc : Continuous ρ) :
    ∃ P : Square d B, IsUnit P.det ∧ ∀ g i j, (P⁻¹ * ρ g * P) i j ∈ R := by
  have hcont : Continuous (columns ρ) := by
    apply continuous_matrix
    intro i j
    have hv : Continuous (fun a : G × Fin d => ρ a.1 i a.2) :=
      continuous_prod_of_discrete_right.mpr fun k => hc.matrix_elem i k
    exact hv.comp (continuous_apply j)
  let u₀ : Fin d → G × Fin d := fun i => (1, i)
  have hu₀ : columns ρ u₀ = 1 := by
    ext i j
    simp [columns, u₀]
  obtain ⟨u, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, Set.mem_univ _⟩
    hcont.matrix_det.norm.continuousOn
  let P := columns ρ u
  have hp : 0 < ‖P.det‖ := by
    apply lt_of_lt_of_le _ (hmax (Set.mem_univ u₀))
    simp [hu₀]
  have hdet := IsUnit.mk0 P.det (norm_pos_iff.mp hp)
  refine ⟨P, hdet, fun g i j => ?_⟩
  rw [integral_iff, ← mul_le_iff_le_one_left hp, ← norm_mul, ← det_replace]
  rw [← mul_assoc, ← mul_assoc, P.mul_nonsing_inv hdet, one_mul]
  rw [show P = columns ρ u from rfl, replace_columns]
  exact hmax (Set.mem_univ _)

/-- A continuous finite-dimensional representation of a compact group has
a continuous integral model with the same characteristic polynomials. -/
theorem integral_model (ρ : G →* Matrix (Fin d) (Fin d) B) (hc : Continuous ρ) :
    ∃ r : G →* Matrix (Fin d) (Fin d) R, (∀ i j, Continuous (fun g => r g i j)) ∧
      ∀ g, (R.subtype.mapMatrix (r g)).charpoly = (ρ g).charpoly := by
  obtain ⟨P, hdet, hint⟩ := integral_basis ρ hc
  let A (g : G) : Square d R := Matrix.of fun i j => ⟨_, hint g i j⟩
  have ha (g : G) : R.subtype.mapMatrix (A g) = P⁻¹ * ρ g * P := rfl
  have hinj : Function.Injective (R.subtype.mapMatrix (m := Fin d)) :=
    Matrix.map_injective R.subtype_injective
  have cancel (X : Square d B) : P * (P⁻¹ * X) = X := by
    rw [← mul_assoc, P.mul_nonsing_inv hdet, one_mul]
  let r : G →* Square d R := {
    toFun := A
    map_one' := by
      apply hinj
      rw [ha, map_one, map_one, mul_one, P.nonsing_inv_mul hdet]
    map_mul' := by
      intro g h
      apply hinj
      rw [ha, map_mul, map_mul, ha, ha]
      simp only [mul_assoc, cancel] }
  refine ⟨r, ?_, ?_⟩
  · intro i j
    have cont : Continuous (fun g => P⁻¹ * ρ g * P) :=
      (continuous_const.matrix_mul hc).matrix_mul continuous_const
    exact (cont.matrix_elem i j).subtype_mk fun g => hint g i j
  · intro g
    change (R.subtype.mapMatrix (A g)).charpoly = _
    rw [ha, Matrix.charpoly_mul_comm, cancel]

private theorem trace_det_of_charpoly {A : Square 2 R} {a b : B}
    (h : (R.subtype.mapMatrix A).charpoly = X ^ 2 - C a * X + C b) :
    (A.trace : B) = a ∧ (A.det : B) = b := by
  have ht : R.subtype A.trace = (R.subtype.mapMatrix A).trace := by
    rw [Matrix.trace_fin_two, map_add, Matrix.trace_fin_two]
    rfl
  change R.subtype A.trace = a ∧ R.subtype A.det = b
  rw [ht, RingHom.map_det, Matrix.trace_eq_neg_charpoly_coeff,
    Matrix.det_eq_sign_charpoly_coeff, h]
  simp [coeff_X_pow]

end ComplexAdic

/-- Specialize the Frobenius polynomial to the chosen simultaneous lifts,
identify the Hecke eigenvalue and pass to an integral model. -/
theorem Deligne.attached {ι : ℂ →+* ℂ_[2]} (h : Deligne ι) : NewformInput ι := by
  intro M _ g
  obtain ⟨ρ, hc, hρ⟩ := h M g
  obtain ⟨r, hr, he⟩ := integral_model ((Units.coeHom _).comp ρ) (Units.continuous_val.comp hc)
  refine ⟨r, hr, ?_⟩
  intro p hp hp₂ hm
  have hgood : ¬ p ∣ 2 * M := by
    rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact not_or.mpr ⟨hp₂, hp.coprime_iff_not_dvd.mp hm⟩
  have hf := hρ p hp hgood (frob p) (frob_spec p hp)
  rw [← ZMod.coe_unitOfCoprime p hm, MulChar.ofUnitHom_coe] at hf
  rw [← g.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hm, map_mul, map_natCast]
  exact trace_det_of_charpoly ((he (frob p)).trans hf)

#print axioms ComplexAdic.integral_model
#print axioms Deligne.attached

end PrimeTwists
