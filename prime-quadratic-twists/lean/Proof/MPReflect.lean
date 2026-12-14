import GQTerm
import MPDiagonal

/-! The dual Dirichlet series at fixed squarefree and square parts of the original modulus. -/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) {M r : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M)
  [NeZero ψ.conductor] {z t : ℂ}

/-- The far expansion is an absolutely convergent sum over the dual Dirichlet index.
The hypothesis on the vertical line records the intended boundary of application. -/
theorem far_term (h8 : 8 ∣ M) (hr : r ≠ 0) (_hz : z.re = 12) (ht : t ∈ farT z)
    (k : ℕ) :
    HasSum (fun l : ℕ => if hl : l ≠ 0 ∧ Squarefree k ∧ (k*r).Coprime M then
      have : NeZero k := ⟨hl.2.1.ne_zero⟩
      (ψ.conductor:ℂ)^(1/2-(1+t-z)) * (r:ℂ)^(-(2+2*z)) * (l:ℂ)^((1+t-z)-1) *
        (modified E t (k*r^2) * phase ψ k r l (1+t-z) * (k:ℂ)^(-(3/2+t)))
      else 0) (tailTerm E M ψ r k z t) := by
  by_cases hk : Squarefree k ∧ (k*r).Coprime M
  · let : NeZero k := ⟨hk.1.ne_zero⟩
    have hc := (Nat.coprime_mul_iff_left.mp hk.2).1
    have ho := Nat.coprime_two_right.mp (hc.of_dvd_right ((by decide : 2 ∣ 8).trans h8))
    have hprim := primitiveTwist_isPrimitive ψ ho hk.1 hc.symm
    have hw : (1+t-z).re < -3/2 := ht.2
    have hw' : 1 < (1-(1+t-z)).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    let ξ := primitiveTwist ψ k
    have hs : HasSum (LSeries.term (fun l : ℕ => ξ⁻¹ l) (1-(1+t-z)))
        (LSeries (fun l : ℕ => ξ⁻¹ l) (1-(1+t-z))) :=
      (DirichletCharacter.LSeriesSummable_of_one_lt_re ξ⁻¹ hw').hasSum
    rw [tailTerm, dite_eq_left ⟨hk.1,hk.2,hr⟩]
    dsimp only
    rw [outer_primitive ψ hr, regL_reflect _ hprim hw]
    refine (((hs.mul_left _).mul_right _).mul_left _).congr_fun ?_
    intro l
    by_cases hl : l ≠ 0
    · rw [dite_eq_left ⟨hl,hk⟩, LSeries.term_of_ne_zero hl]
      dsimp only [phase, ξ]
      have hp : (k:ℂ)^(-(3/2+t)) =
          (k:ℂ)^(-(1+z)) * (k:ℂ)^(1/2-(1+t-z)) := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hk.1.ne_zero)]
        congr 1
        ring
      rw [div_eq_mul_inv ((primitiveTwist ψ k)⁻¹ l), ← Complex.cpow_neg, neg_sub, moment_nat_mul_cpow,
        moment_sq_cpow, moment_nat_mul_cpow, hp]
      ac_rfl
    · replace hl := not_not.mp hl
      subst l
      simp [LSeries.term_zero]
  · rw [tailTerm, dite_eq_right (fun hh => hk ⟨hh.1,hh.2.1⟩)]
    simpa only [hk, and_false, dite_false] using (hasSum_zero (α := ℂ) (β := ℕ))

end PrimeTwists.Moment
