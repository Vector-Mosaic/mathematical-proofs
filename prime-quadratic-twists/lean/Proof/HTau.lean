import HTauOrder
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted

/-!
# Local homogeneous lifts of the parametrization along the upper half-plane

In the standard period basis the coefficients of the curve and coordinates
of the marked point vary continuously. A chart nonzero at one parameter
then provides homogeneous coordinates in a neighborhood. The coordinate
conventions at the origin include level one.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Complex UpperHalfPlane WeierstrassCurve.Affine
open scoped Classical UpperHalfPlane WeierstrassCurve Topology
open Filter

variable {B : ShortCurve} {n : ℕ}

theorem x_eq (L : PeriodPair) (z : ℂ) :
    (L.weierstrassPoint z).xCoord = L.weierstrassP z := by
  by_cases h : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem h, Point.xCoord_zero]
    exact (L.weierstrassP_coe ⟨z,h⟩).symm
  rw [L.weierstrassPoint_of_notMem h, Point.xCoord_some]

theorem y_eq (L : PeriodPair) (z : ℂ) :
    (L.weierstrassPoint z).yCoord = L.derivWeierstrassP z / 2 := by
  by_cases h : z ∈ L.lattice
  · have hz : L.derivWeierstrassP z = 0 := L.derivWeierstrassP_coe ⟨z,h⟩
    rw [L.weierstrassPoint_of_mem h, Point.yCoord_zero, hz, zero_div]
  rw [L.weierstrassPoint_of_notMem h, Point.yCoord_some]

private theorem chart_continuous (c : Chart) : Continuous (@atTriple ℂ _ c) := by
  apply continuous_pi
  intro j
  unfold atTriple
  simp_rw [← MvPolynomial.eval_map]
  exact MvPolynomial.continuous_eval _

def standardTuple (n : ℕ) (τ : ℍ) : Fin 7 → ℂ :=
  tuple τ.periodPair.ellipticLatticeModel (τ.periodPair.weierstrassPoint (1 / (n : ℂ)))

private theorem standard_continuous (n : ℕ) : Continuous (standardTuple n) := by
  have hx : Continuous fun τ : ℍ => τ.periodPair.weierstrassP (1 / (n : ℂ)) := by
    simpa using (TauCeti.EisensteinSeries.mdifferentiable_weierstrassP_periodPair_div
      (N := n) ![0, 1]).continuous
  have hy : Continuous fun τ : ℍ => τ.periodPair.derivWeierstrassP (1 / (n : ℂ)) := by
    simpa using (TauCeti.EisensteinSeries.mdifferentiable_derivWeierstrassP_periodPair_div
      (N := n) ![0, 1]).continuous
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (mdifferentiable_g₂_periodPair.continuous.div_const 4).neg
  · exact (mdifferentiable_g₃_periodPair.continuous.div_const 4).neg
  · change Continuous fun τ : ℍ => (τ.periodPair.weierstrassPoint (1 / (n : ℂ))).xCoord
    simp_rw [x_eq]
    exact hx
  · change Continuous fun τ : ℍ => (τ.periodPair.weierstrassPoint (1 / (n : ℂ))).yCoord
    simp_rw [y_eq]
    exact hy.div_const 2

/-- Every standard cyclic marking has locally continuous homogeneous
coordinates after application of any rational parametrization. -/
theorem lifted_atTau (P : Parameter B n) (hn : n ≠ 0) : Lifted (atTau P) := by
  intro τ
  obtain ⟨c, hc, hz⟩ := P.covers _ _ (atTau_order τ hn)
  let r := atTriple c ∘ standardTuple n
  have hr : ContinuousAt r τ :=
    ((chart_continuous c).comp (standard_continuous n)).continuousAt
  refine ⟨r, hr, ?_⟩
  exact (hr.eventually_ne (show r τ ≠ 0 from hz)).mono fun z he =>
    P.regular _ _ (atTau_order z hn) c hc he

#print axioms lifted_atTau
end PrimeTwists.Hecke
