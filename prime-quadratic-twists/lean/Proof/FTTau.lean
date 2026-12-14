import FTBase
import HTau

/-!
# Holomorphic parameter along the upper half-plane

The level point has coordinates given by division values in the standard
period basis. A polynomial chart that survives at the marked curve gives
an analytic homogeneous lift near that parameter.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Complex UpperHalfPlane WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve UpperHalfPlane Topology Manifold

variable {B : ShortCurve} {n : ℕ}

private theorem analytic_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (u : Fin m → ℂ) :
    AnalyticAt ℂ (fun z => MvPolynomial.eval z p) u := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt _)

/-- Evaluation of the three chart polynomials is analytic at every tuple. -/
theorem analytic_atTriple (c : Chart) (u : Fin 7 → ℂ) :
    AnalyticAt ℂ (@atTriple ℂ _ c) u := by
  apply analyticAt_pi_iff.mpr
  intro i
  unfold atTriple
  simp_rw [← MvPolynomial.eval_map]
  exact analytic_eval _ _

private theorem analytic_period {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

/-- The period model and its marked point vary analytically in the complex
coordinate on the upper half-plane, also when the level is one. -/
theorem analytic_standardTuple (n : ℕ) (τ : ℍ) :
    AnalyticAt ℂ (standardTuple n ∘ ofComplex) (τ : ℂ) := by
  have hx : MDiff (fun z : ℍ => z.periodPair.weierstrassP (1 / (n : ℂ))) := by
    simpa using TauCeti.EisensteinSeries.mdifferentiable_weierstrassP_periodPair_div
      (N := n) ![0, 1]
  have hy : MDiff (fun z : ℍ => z.periodPair.derivWeierstrassP (1 / (n : ℂ))) := by
    simpa using TauCeti.EisensteinSeries.mdifferentiable_derivWeierstrassP_periodPair_div
      (N := n) ![0, 1]
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact ((analytic_period mdifferentiable_g₂_periodPair τ).div_const (c := 4)).neg
  · exact ((analytic_period mdifferentiable_g₃_periodPair τ).div_const (c := 4)).neg
  · change AnalyticAt ℂ
      (fun z => ((ofComplex z).periodPair.weierstrassPoint (1 / (n : ℂ))).xCoord) _
    simp_rw [Hecke.x_eq]
    exact analytic_period hx τ
  · change AnalyticAt ℂ
      (fun z => ((ofComplex z).periodPair.weierstrassPoint (1 / (n : ℂ))).yCoord) _
    simp_rw [Hecke.y_eq]
    exact (analytic_period hy τ).div_const

/-- Evaluate a chart nonzero at the marked curve. Its three analytic
coordinates still represent the parametrization in a neighborhood. -/
theorem hol_atTau (P : Parameter B n) (hn : n ≠ 0) : Hol (atTau P) := by
  intro τ
  obtain ⟨c, hc, hz⟩ := P.covers _ _ (atTau_order τ hn)
  let r := atTriple c ∘ (standardTuple n ∘ ofComplex)
  have hr : AnalyticAt ℂ r (τ : ℂ) := (analytic_atTriple c _).comp (analytic_standardTuple n τ)
  have hne : r (τ : ℂ) ≠ 0 := by
    simp only [r, Function.comp_apply, ofComplex_apply]
    exact hz
  refine ⟨r, hr, ?_⟩
  exact (hr.continuousAt.eventually_ne hne).mono fun z he =>
    P.regular _ _ (atTau_order (ofComplex z) hn) c hc he

#print axioms analytic_atTriple
#print axioms analytic_standardTuple
#print axioms hol_atTau
end PrimeTwists.ModularMap
