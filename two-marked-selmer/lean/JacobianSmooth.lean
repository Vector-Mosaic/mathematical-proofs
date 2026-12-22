import JacobianRank
import OrbitGeometric

/-!
# Regular values and local analytic sections

The tangent condition holds over the full open locus Δ(r+2s) ≠ 0.
-/
open Matrix Filter Topology
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

section Base
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
theorem analytic_invariant (x : V K) : AnalyticAt K invariant x :=
  AnalyticAt.pi (fun i => analytic_coord x i)

theorem local_section {B : Mat K} (h : Regular B) :
    ∃ σ : Y K → V K, σ (invariant (pack B)) = pack B ∧
      ∀ᶠ y in 𝓝 (invariant (pack B)), AnalyticAt K σ y ∧ invariant (σ y) = y := by
  obtain ⟨R,hR⟩ := h.2
  let s : Y K → V K := fun y => pack B + R y
  let f := invariant ∘ s
  have hs : s 0 = pack B := by simp [s]
  have a (y : Y K) : AnalyticAt K s y := analyticAt_const.fun_add (R.analyticAt y)
  have a₀ : AnalyticAt K f 0 := (analytic_invariant _).comp (a 0)
  have e : dp (s 0) ∘L R = (ContinuousLinearEquiv.refl K (Y K)).toContinuousLinearMap := by
    rw [hs]
    exact ContinuousLinearMap.ext hR
  have d : HasStrictFDerivAt f (ContinuousLinearEquiv.refl K (Y K)).toContinuousLinearMap 0 :=
    e ▸ (strict_dp (s 0)).comp 0 (R.hasStrictFDerivAt.const_add (pack B))
  let g := HasStrictFDerivAt.localInverse f (ContinuousLinearEquiv.refl K (Y K)) 0 d
  have ag : AnalyticAt K g (f 0) :=
    (d.toOpenPartialHomeomorph f).analyticAt_symm' d.mem_toOpenPartialHomeomorph_source a₀
      d.hasFDerivAt.fderiv
  rw [← hs]
  change ∃ σ : Y K → V K, σ (f 0) = s 0 ∧ _
  refine ⟨s ∘ g,congrArg s d.localInverse_apply_image,?_⟩
  filter_upwards [((a _).comp ag).eventually_analyticAt,d.eventually_right_inverse] with y ha he
  exact ⟨ha,he⟩

end Base

section Smooth
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

theorem smooth_regular (L : Type) [NontriviallyNormedField L] [NormedAlgebra K L]
    [IsAlgClosed L] [CharZero L] {B : Mat K} {a b r s : K}
    (hb : label B = (a,b,r,s)) (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0) :
    Regular B := by
  let f := algebraMap K L
  have hd' : (weier (f a) (f b) (f r) (f s)).Δ ≠ 0 := by
    have e : (weier (f a) (f b) (f r) (f s)) = (weier a b r s).map f := by
      simp [weier,WeierstrassCurve.map]
    rw [e,WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff f f.injective).mpr hd
  have hr' : f r + 2 * f s ≠ 0 := by
    simpa only [map_add,map_mul,map_ofNat] using (map_ne_zero_iff f f.injective).mpr hr
  have hb' : label (B.map f) = (f a,f b,f r,f s) := by
    have e (i : Fin 4) := (labels_map f B i).symm
    rw [hb] at e
    exact Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (e 3)))
  obtain ⟨g,hg⟩ := (smooth_fiber hd' hr').mp hb'
  obtain ⟨g,rfl⟩ := project_surjective g
  exact regular_of_geometric B g.property hg.symm

theorem smooth_real {B : Mat ℝ} {a b r s : ℝ} (hb : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0) : Regular B :=
  smooth_regular ℂ hb hd hr

theorem smooth_padic {p : ℕ} [Fact p.Prime] {B : Mat ℚ_[p]} {a b r s : ℚ_[p]}
    (hb : label B = (a,b,r,s)) (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0) :
    Regular B := by
  let _ := spectralNorm.nontriviallyNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  let _ := spectralNorm.normedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p])
  exact smooth_regular (AlgebraicClosure ℚ_[p]) hb hd hr

end Smooth
end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.smooth_real
#print axioms TwoMarked.Jacobian.smooth_padic
#print axioms TwoMarked.Jacobian.local_section
