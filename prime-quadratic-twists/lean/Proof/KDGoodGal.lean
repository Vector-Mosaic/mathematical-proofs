import KDGoodGalLocal
import KDGood
import KDInr
import KDIsogGal

/-!
# Fixing prime torsion at every other place of good reduction

Outside finitely many primes one can use the given equation. At a
remaining place choose a single good equation and an isomorphism to it,
then fix those data on a neighbourhood independent of the torsion prime.
-/

noncomputable section
namespace PrimeTwists.Descent

open WeierstrassCurve TauCeti Isogeny Filter TateReduction
open scoped Classical WeierstrassCurve Topology

private theorem integral_at_large (x : Tate.K) :
    ∀ᶠ r : ℕ in atTop, ∀ [Fact r.Prime], valuation r x ≤ 1 := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Tate.K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  filter_upwards [eventually_gt_atTop d.natAbs] with r hr
  intro h
  have hc : r.Coprime d.natAbs := h.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hr)
  have hmul : valuation r (d • x) ≤ 1 := by
    have hi : _root_.IsIntegral (valuation r).valuationSubring (d • x) := hint.tower_top
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    rw [← ha]
    exact a.property
  rwa [zsmul_eq_mul, map_mul, Tate.int_unit_of_coprime (valuation r) (valuation_prime r) hc,
    one_mul] at hmul

/-- The five coefficients and inverse discriminant are integral for all
sufficiently large primes. -/
theorem good_at_large (W : WeierstrassCurve Tate.K) [W.IsElliptic] :
    ∀ᶠ r : ℕ in atTop, ∀ [Fact r.Prime],
      ∃ _ : W.IsIntegral (valuation r).valuationSubring,
        (integralModel (valuation r).valuationSubring W).IsElliptic := by
  filter_upwards [integral_at_large W.a₁, integral_at_large W.a₂, integral_at_large W.a₃,
    integral_at_large W.a₄, integral_at_large W.a₆, integral_at_large W.Δ⁻¹]
    with r h₁ h₂ h₃ h₄ h₆ hd
  intro hr
  let v := valuation r
  have hi : W.IsIntegral v.valuationSubring := isIntegral_of_exists_lift _
    ⟨⟨W.a₁, h₁⟩, rfl⟩ ⟨⟨W.a₂, h₂⟩, rfl⟩ ⟨⟨W.a₃, h₃⟩, rfl⟩ ⟨⟨W.a₄, h₄⟩, rfl⟩ ⟨⟨W.a₆, h₆⟩, rfl⟩
  refine ⟨hi, ?_⟩
  rw [isElliptic_iff, (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one,
    integralModel_Δ_eq]
  apply le_antisymm
  · rw [← integralModel_Δ_eq v.valuationSubring W]
    exact (integralModel v.valuationSubring W).Δ.property
  · have hle : v W.Δ⁻¹ * v W.Δ ≤ v W.Δ := mul_le_of_le_one_left zero_le hd
    rwa [← map_mul, inv_mul_cancel₀ W.isUnit_Δ.ne_zero, map_one] at hle

theorem galTorsion_inr {W : WeierstrassCurve Tate.K} [W.IsElliptic]
    {q r : ℕ} [Fact q.Prime] [Fact r.Prime] (hrq : r ≠ q)
    [W.IsIntegral (valuation r).valuationSubring]
    [(integralModel (valuation r).valuationSubring W).IsElliptic]
    {g : GQ} (hW : W.map g.toRingHom = W) (hg : Inr r g) :
    galTorsion hW q = 1 := by
  apply galTorsion_good (valuation r) hW hg
  apply Tate.nat_unit_of_coprime (valuation r) (valuation_prime r)
  exact (Nat.coprime_primes (Fact.out : r.Prime) (Fact.out : q.Prime)).mpr hrq

#print axioms good_at_large
#print axioms galTorsion_inr

/-- Only the finitely many places where the given equation may fail to
be good require extra conditions on g. For each such place one single
isomorphism works at every torsion prime. -/
theorem near_good_gal (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (hj : ∀ (r : ℕ) [Fact r.Prime], valuation r W.j ≤ 1) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ (hW : W.map g.toRingHom = W)
      (q r : ℕ) [Fact q.Prime] [Fact r.Prime], r ≠ q → Inr r g → galTorsion hW q = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (good_at_large W)
  have small : ∀ᶠ g : GQ in 𝓝 1, ∀ r ∈ Finset.range N, ∀ [Fact r.Prime],
      ∀ (hW : W.map g.toRingHom = W) (q : ℕ) [Fact q.Prime],
        r ≠ q → Inr r g → galTorsion hW q = 1 := by
    rw [eventually_all_finset]
    intro r _
    rw [eventually_all]
    intro hr
    obtain ⟨M,hell,hint,_,hgood,_,e,he⟩ := good_exists (valuation r) W (hj r)
    filter_upwards [near_fix_curve M, near_one_iso e he] with g hM hi
    intro hW q hq hne hin
    exact hi hW hM q (galTorsion_inr hne hM hin)
  filter_upwards [small] with g hg
  intro hW q r hq hr hne hin
  rcases lt_or_ge r N with hlt | hge
  · exact hg r (Finset.mem_range.mpr hlt) hW q hne hin
  · obtain ⟨hint,hgood⟩ := hN r hge
    exact galTorsion_inr hne hW hin

/-- A fixed open normal subgroup works for every pair of distinct primes. -/
theorem good_gal (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (hj : ∀ (r : ℕ) [Fact r.Prime], valuation r W.j ≤ 1) :
    ∃ H : Subgroup GQ, H.Normal ∧ IsOpen (H : Set GQ) ∧
      ∃ hW : ∀ g : H, W.map g.val.toRingHom = W,
        ∀ (q r : ℕ) [Fact q.Prime] [Fact r.Prime], r ≠ q →
          ∀ g : H, Inr r g.val → galTorsion (hW g) q = 1 := by
  obtain ⟨H,hn,ho,h⟩ := exists_normal_near_one ((near_fix_curve W).and (near_good_gal W hj))
  exact ⟨H, hn, ho, fun g => (h g).1, fun q r _ _ hne g => (h g).2 (h g).1 q r hne⟩

#print axioms near_good_gal
#print axioms good_gal

end PrimeTwists.Descent
