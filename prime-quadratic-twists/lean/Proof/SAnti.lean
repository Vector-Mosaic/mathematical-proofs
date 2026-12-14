import SProbes
import PrimeTwists.Sah

/-!
# Measuring division of a quadratic eigenpoint

Twisting turns the eigenpoint into a rational point. A fixed integral
coordinate of this rational point controls its divisibility uniformly
in the prime power. Squaring the Galois element kills the quadratic
character and doubles the translation on the twist.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

theorem anti_measure (E : ShortCurve) {D : ℤ} (κ : QuadraticAction D) (hD : D < 0)
    (Y : Tate.Points E.model) (hy : addOrderOf Y = 0)
    (ha : ∀ g : GQ, Tate.act E.model g Y = (κ.χ g : ℤ) • Y) :
    ∃ (E' : ShortCurve) (K : ℕ), 0 < K ∧ ∀ {ℓ j C : ℕ}, ℓ.Prime →
      Control E' (ℓ^j) C → ∀ U : Tate.Points E.model, (ℓ^j : ℕ) • U = Y →
      ∃ x : GQ, Quiet E (ℓ^j) x ∧ κ.χ x = 1 ∧
        ℓ^j ∣ C * K * addOrderOf (Tate.act E.model x U - U) := by
  have hd : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne
  let E' := E.twist D hd
  let e := Tate.twistEquiv E hd κ
  obtain ⟨R,hR,ho⟩ := Tate.twist_descent E hd κ Y ha
  obtain ⟨θ,hθ⟩ := Tate.integral_coordinate R (ho.trans hy)
  refine ⟨E', (θ R).natAbs * 2, Nat.mul_pos (Int.natAbs_pos.mpr hθ) (by decide), ?_⟩
  intro ℓ j C hp h U hU
  let T := e.symm U
  have hT : (ℓ^j : ℕ) • T = Tate.rational E'.model R := by
    apply e.injective
    rw [map_nsmul, show e T = U from e.apply_symm_apply _, hU]
    exact hR.symm
  obtain ⟨g,hg,hdvd⟩ := rational_measure hp h R T hT θ.toAddMonoidHom
  have hχ : κ.χ (g^2) = 1 := by rw [map_pow, sq, Int.units_mul_self]
  refine ⟨g^2, ?_, hχ, ?_⟩
  · intro X hX
    obtain ⟨V,rfl⟩ := e.surjective X
    have hV : (ℓ^j : ℕ) • V = 0 := e.injective (by rw [map_nsmul, hX, map_zero])
    have he := congrArg e (hg.pow 2 V hV)
    rw [Tate.twistEquiv_act, hχ, Units.val_one, one_zsmul] at he
    exact he
  · have he : e (rationalCocycle E' T (g^2)) = Tate.act E.model (g^2) U - U := by
      rw [rationalCocycle, map_sub, Tate.twistEquiv_act, hχ, Units.val_one, one_zsmul,
        show e T = U from e.apply_symm_apply _]
    have hdoubled := (rational_test hT).pow hg (by simp) 2
    have hd' : addOrderOf (rationalCocycle E' T g) ∣
        2 * addOrderOf (Tate.act E.model (g^2) U - U) := by
      have ho' : addOrderOf (e (rationalCocycle E' T (g^2))) =
          addOrderOf (rationalCocycle E' T (g^2)) :=
        addOrderOf_injective e.toAddMonoidHom e.injective _
      rw [← he, ho', hdoubled,
        addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm, mul_smul, addOrderOf_nsmul_eq_zero]
    rw [← mul_assoc C, mul_assoc (C * (θ R).natAbs)]
    exact hdvd.trans (mul_dvd_mul_left _ hd')

#print axioms anti_measure

end PrimeTwists.ShaProof
