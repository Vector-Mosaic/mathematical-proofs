import JacobianParameter

/-! # Exact derivative of the orbit chart, including all transverse scales -/
open Matrix Filter Topology
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

variable {K : Type} [NontriviallyNormedField K]

def transversals (σ : Y K → V K) (u : Y K) (j : Fin 4) : Mat K :=
  pack.symm (fderiv K σ u (Pi.single j 1))

theorem proj_transversals {σ : Y K → V K} {u : Y K} (h : AnalyticAt K σ u) :
    projection (pack.symm (σ u)) * rows (transversals σ u) =
      LinearMap.toMatrix' (fderiv K (invariant ∘ σ) u).toLinearMap := by
  have e := (strict_dp (σ u)).hasFDerivAt.comp u h.differentiableAt.hasFDerivAt
  ext i j
  apply (proj_eval (pack.symm (σ u)) (transversals σ u) i j).trans
  simp [transversals,LinearMap.toMatrix'_apply,e.fderiv]

theorem deriv_shift {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {f : (ι → K) → κ → K} {x : ι → K} (h : AnalyticAt K f x) (j : ι) :
    HasDerivAt (fun t => f (shift x j t)) (fderiv K f x (Pi.single j 1)) 0 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (deriv_line (K := K) x (Pi.single j 1)) (by simp [shift])

variable [CompleteSpace K]

theorem deriv_parameter_left (σ : Y K → V K) {v : V K} (hv : Valid v) (i : Fin 4) (j : Fin 3) :
    HasDerivAt (fun t => parameter σ (shift v (.inl (j,i)) t))
      (pack (slot (transform (group v) (pack.symm (σ (y v)))) i (column (z v i) j))) 0 := by
  simp only [parameter,shift_y,shift_slot]
  exact deriv_slot_chart (hv i) _ rfl j

theorem deriv_parameter_right {σ : Y K → V K} {v : V K} (hσ : AnalyticAt K σ (y v)) (i : Fin 4) :
    HasDerivAt (fun t => parameter σ (shift v (.inr i) t))
      (pack (transform (group v) (transversals σ (y v) i))) 0 := by
  let F := (pack.toLinearMap.comp ((action (group v)).comp pack.symm.toLinearMap)).toContinuousLinearMap
  simp only [parameter,shift_z,shift_coord]
  exact F.hasFDerivAt.comp_hasDerivAt 0 (deriv_shift hσ i)

theorem derivative_matrix {σ : Y K → V K} {v : V K} (hv : Valid v)
    (hσ : AnalyticAt K σ (y v)) :
    LinearMap.toMatrix' (fderiv K (parameter σ) v).toLinearMap =
      square (transform (group v) (pack.symm (σ (y v))))
        (transform (group v) ∘ transversals σ (y v)) * frame4 v := by
  have a := analytic_parameter σ hv hσ
  ext t j
  rw [LinearMap.toMatrix'_apply]
  rcases j with ⟨j,i⟩ | i
  · rw [frame4_left]
    exact congrFun ((deriv_shift a _).unique (deriv_parameter_left σ hv i j)) t
  · rw [frame4_right]
    exact congrFun ((deriv_shift a _).unique (deriv_parameter_right hσ i)) t

theorem det_parameter {σ : Y K → V K} {v : V K} (hv : Valid v)
    (hσ : AnalyticAt K σ (y v)) (h : Regular (pack.symm (σ (y v)))) :
    LinearMap.det (fderiv K (parameter σ) v).toLinearMap =
      48 * LinearMap.det (fderiv K (invariant ∘ σ) (y v)).toLinearMap := by
  rw [← LinearMap.det_toMatrix',derivative_matrix hv hσ,det_mul,
    frame4_det hv,mul_one,det_square,jac_transport ((group_factor hv).trans_ne one_ne_zero),
    group_factor hv,one_pow,one_mul,h.1,proj_transversals hσ,LinearMap.det_toMatrix']

def scale (m : K) : Y K →L[K] Y K :=
  (Matrix.diagonal ![m,m^3,m^2,m^2]).toLin'.toContinuousLinearMap

theorem scale_det (m : K) : LinearMap.det (scale m).toLinearMap = m^8 := by
  change LinearMap.det (Matrix.diagonal ![m,m^3,m^2,m^2]).toLin' = _
  rw [LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_four]
  simp
  ring

theorem scale_labels (m : K) (A : Data K) : scale m (labels A) = labels (dilate m A) := by
  change Matrix.diagonal ![m,m^3,m^2,m^2] *ᵥ labels A = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal,labels,dilate]

/-- The full Jacobian with arbitrary dilation. At m=4 this is 48·4⁸. -/
theorem chart_jacobian {σ : Y K → V K} {v : V K} {m : K} (hv : Valid v)
    (hσ : AnalyticAt K σ (y v)) (h : Regular (pack.symm (σ (y v))))
    (he : ∀ᶠ a in 𝓝 (y v), invariant (σ a) = scale m a) :
    LinearMap.det (fderiv K (parameter σ) v).toLinearMap = 48 * m^8 := by
  have e : invariant ∘ σ =ᶠ[𝓝 (y v)] scale m := he
  rw [det_parameter hv hσ h,e.fderiv_eq,(scale m).hasFDerivAt.fderiv,scale_det]

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.chart_jacobian
