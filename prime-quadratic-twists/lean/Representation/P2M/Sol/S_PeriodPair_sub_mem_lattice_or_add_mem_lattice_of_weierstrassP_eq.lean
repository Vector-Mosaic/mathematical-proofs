-- Modified for Lean 4.36.0 and mathlib fc4f59e5, December 2026. See PORTING.md.
import Mathlib
import Definitions.Def_PeriodPair_Uniformization
import Theorems.Thm_PeriodPair_isUniformization_toPoint
import Theorems.Thm_PeriodPair_discriminant_ne_zero
import P2M.Util
namespace P2MW.S_PeriodPair_sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq

set_option autoImplicit false

noncomputable section

open PeriodPair

theorem solution (L : PeriodPair) {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice) (h : L.weierstrassP a = L.weierstrassP b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have hΔ : L.DiscriminantNeZero := PeriodPair.discriminant_ne_zero L
  obtain ⟨hadd, -, hker⟩ := PeriodPair.isUniformization_toPoint L hΔ

  have hneg : ∀ z : ℂ, L.toPoint hΔ (-z) = -L.toPoint hΔ z := by
    intro z
    have h0 := hadd z (-z)
    rw [add_neg_cancel, toPoint_zero] at h0
    exact (neg_eq_of_add_eq_zero_right h0.symm).symm
  have hpm : L.toPoint hΔ a = L.toPoint hΔ b ∨ L.toPoint hΔ a = -L.toPoint hΔ b := by
    rw [toPoint_of_notMem L hΔ ha, toPoint_of_notMem L hΔ hb]
    exact WeierstrassCurve.Affine.Point.X_eq_iff.mp h
  rcases hpm with hab | hab
  · left
    apply hker
    rw [sub_eq_add_neg, hadd, hneg, hab, add_neg_cancel]
  · right
    apply hker
    rw [hadd, hab, neg_add_cancel]
