import ProjectionBase

/-!
# The character of the varying component

The two possible signs at complex conjugation give the same character on
the projection. Replacing conjugation by any other element outside the
quadratic kernel changes the action on the genus point by precisely the
sign needed to leave the projection unchanged.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- The projection transforms by the character of the varying twist. -/
theorem part_eigen (Y : ClassPoint B D d) (h : D * d < 0) (g : GQ) :
    Tate.act B.model g (part Y) = (Y.qd.χ g : ℤ) • part Y := by
  have hc := Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  rcases Tate.biquadratic_eigen B Y.qD Y.qd Y.point cc hc Y.eigen with
    ⟨hs, _, hp, _⟩ | ⟨_, hs, _, hm⟩
  · simpa [part, hs] using hp g
  · simpa [part, hs] using hm g

/-- An element separating the two quadratic characters can replace complex
conjugation, with its fixed-twist sign retained in the formula. -/
theorem part_at (Y : ClassPoint B D d) (h : D * d < 0) (σ : GQ)
    (hi : (Y.qD.χ * Y.qd.χ) σ = -1) :
    part Y = Y.point - (Y.qD.χ σ : ℤ) • Tate.act B.model σ Y.point := by
  have hc : (Y.qD.χ * Y.qd.χ) cc = -1 :=
    Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  have hk : (Y.qD.χ * Y.qd.χ) (σ⁻¹ * cc) = 1 := by
    rw [map_mul, map_inv, hi, hc, inv_mul_cancel]
  have ht : Y.qD.χ (σ⁻¹ * cc) = Y.qd.χ (σ⁻¹ * cc) := by
    rw [MonoidHom.mul_apply, ← eq_inv_iff_mul_eq_one] at hk
    rw [hk]
    rcases Int.units_eq_one_or (Y.qd.χ (σ⁻¹ * cc)) with hs | hs <;> simp [hs]
  have he := congrArg (Tate.act B.model σ) (Y.eigen _ ht)
  rw [← Tate.act_mul, mul_inv_cancel_left, map_zsmul] at he
  have hs : Y.qD.χ σ * Y.qd.χ (σ⁻¹ * cc) = Y.qD.χ cc := by
    rw [← ht, ← map_mul, mul_inv_cancel_left]
  rw [part, he, ← hs, Units.val_mul, mul_smul]
  rcases Int.units_eq_one_or (Y.qd.χ (σ⁻¹ * cc)) with hu | hu <;> simp [hu]

#print axioms part_eigen
#print axioms part_at
end PrimeTwists.Varying
