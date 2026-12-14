import TestSingleGood

/-!
# The dyadic part of a torsion genus point

At one prime in each discriminant, an inertia element fixes the
four-torsion while reversing just one of the two quadratic signs.
-/

noncomputable section
namespace PrimeTwists.Witness
open Canonical Varying Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- The rational curve has no nonzero rational point killed by two. -/
def NoTwo (B : ShortCurve) : Prop :=
  ∀ R : B.model.toAffine.Point, (2 : ℕ) • R = 0 → R = 0

theorem rational_two (Y : ClassPoint B D d) (h : HeegnerPair (conductor B) D d)
    (m : ℕ) (h4 : (4 : ℕ) • (m • Y.point) = 0) :
    (2 : ℕ) • (m • Y.point) = 0 ∧
      ∃ R : B.model.toAffine.Point, Tate.rational B.model R = m • Y.point := by
  have hb : 2 < d.natAbs := by have := h.modd.eq; have := h.other; omega
  obtain ⟨g,hg,hgD,hgd⟩ := inertia_sign Y.qD Y.qd h.fixed (by have := h.big; omega)
    h.cop (pair_avoids (conductor_ne B) (reverse_pair h hb)) (m • Y.point) h4
  obtain ⟨k,hk,hkd,hkD⟩ := inertia_sign Y.qd Y.qD h.varying h.other
    h.cop.symm (pair_avoids (conductor_ne B) h) (m • Y.point) h4
  let T := m • Y.point
  have he (σ : GQ) (hs : Y.qD.χ σ = Y.qd.χ σ) :
      Tate.act B.model σ T = (Y.qd.χ σ : ℤ) • T := by
    unfold T
    rw [map_nsmul, Y.eigen σ hs, smul_comm]
  have hneg : T = -T := by
    have h' := he (g*k) (by rw [map_mul,map_mul,hgD,hkD,hgd,hkd,one_mul,mul_one])
    rw [Tate.act_mul, map_mul,hgd,hkd,one_mul, Units.val_neg,Units.val_one,neg_one_zsmul] at h'
    exact ((congrArg (Tate.act B.model g) hk).trans hg).symm.trans h'
  refine ⟨by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg, ?_⟩
  apply Tate.rational_of_fixed
  intro σ
  have fixed (u : GQ) (hu : Y.qD.χ u = Y.qd.χ u) : Tate.act B.model u T = T := by
    rw [he u hu]
    rcases Int.units_eq_one_or (Y.qd.χ u) with h'|h' <;> simp [h', hneg.symm]
  by_cases hσ : Y.qD.χ σ = Y.qd.χ σ
  · exact fixed σ hσ
  have hsign : Y.qD.χ (σ*g) = Y.qd.χ (σ*g) := by
    rw [map_mul,map_mul,hgD,hgd]
    rcases Int.units_eq_one_or (Y.qD.χ σ) with h₁|h₁ <;>
      rcases Int.units_eq_one_or (Y.qd.χ σ) with h₂|h₂ <;> simp [h₁,h₂] at hσ ⊢
  have h' := fixed (σ*g) hsign
  rw [Tate.act_mul] at h'
  exact (congrArg (Tate.act B.model σ) hg).symm.trans h'

theorem four_not_dvd (Y : ClassPoint B D d) (h : HeegnerPair (conductor B) D d)
    (ht : addOrderOf Y.point ≠ 0) : ¬ 4 ∣ addOrderOf Y.point := by
  rintro ⟨m, hm⟩
  have h4 : (4 : ℕ) • (m • Y.point) = 0 := by
    rw [← mul_smul, ← hm, addOrderOf_nsmul_eq_zero]
  have he := (rational_two Y h m h4).1
  rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero] at he
  have hp := Nat.le_of_dvd (by omega : 0 < 2 * m) he
  omega

theorem two_not_dvd (Y : ClassPoint B D d) (h : HeegnerPair (conductor B) D d)
    (hn : NoTwo B) (ht : addOrderOf Y.point ≠ 0) : ¬ 2 ∣ addOrderOf Y.point := by
  rintro ⟨m, hm⟩
  have h2 : (2 : ℕ) • (m • Y.point) = 0 := by
    rw [← mul_smul, ← hm, addOrderOf_nsmul_eq_zero]
  have h4 : (4 : ℕ) • (m • Y.point) = 0 := by
    rw [show 4 = 2 * 2 by decide, mul_smul, h2, nsmul_zero]
  obtain ⟨R,hR⟩ := (rational_two Y h m h4).2
  have hz : R = 0 := hn R ((Tate.rational_injective B.model) (by rw [map_nsmul,hR,h2,map_zero]))
  rw [hz, map_zero] at hR
  have hp := Nat.le_of_dvd (by omega : 0 < m) (addOrderOf_dvd_of_nsmul_eq_zero hR.symm)
  omega

#print axioms rational_two
#print axioms four_not_dvd
#print axioms two_not_dvd
end PrimeTwists.Witness
