import TCUniformization
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Period models for all complex elliptic curves

If the modular invariant omitted a value a, the reciprocal of j − a would
be a holomorphic level-one form of weight zero tending to zero at infinity.
Constancy would force it to vanish identically. Equality of the resulting
invariants gives a change of variables of degree one.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Filter Topology UpperHalfPlane TauCeti.ModularForm
open scoped Classical MatrixGroups Manifold ModularForm

private theorem tendsto_reciprocal (a : ℂ) :
    Tendsto (fun τ : ℍ ↦ 1 / (j τ - a)) atImInfty (𝓝 0) := by
  have hq := qParam_tendsto_atImInfty one_pos
  have hd := tendsto_qParam_mul_j_atImInfty.sub (hq.mul_const a)
  rw [zero_mul, sub_zero] at hd
  have h := hq.div hd one_ne_zero
  rw [zero_div] at h
  refine h.congr fun τ ↦ ?_
  rw [Pi.div_apply, ← mul_sub, div_mul_eq_div_div, div_self (Function.Periodic.qParam_ne_zero _)]

/-- The modular invariant attains every complex value. -/
theorem j_surjective : Function.Surjective j := by
  intro a
  by_contra! ha
  let f : ℍ → ℂ := fun τ ↦ 1 / (j τ - a)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext τ
    simp only [ModularForm.SL_slash_apply, f, j_smul_SL2Z, neg_zero, zpow_zero, mul_one]
  have ht : Tendsto f atImInfty (𝓝 0) := tendsto_reciprocal a
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun := f
      slash_action_eq' := by
        rintro _ ⟨γ, rfl⟩
        exact hs γ
      holo' := mdifferentiable_const.div (j_mdifferentiable.sub mdifferentiable_const)
        (fun τ ↦ sub_ne_zero.mpr (ha τ))
      bdd_at_cusps' := by
        intro c hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hs]
        exact ht.isBigO_one ℝ }
  obtain ⟨d, hd⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = Function.const ℍ d at hd
  rw [hd] at ht
  have hz : d = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (ha I)) ((congrFun hd I).trans hz)

open TauCeti Isogeny WeierstrassCurve

/-- Every complex elliptic curve is isomorphic to the model of a period pair. -/
theorem period_model (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ L : PeriodPair, ∃ e : Isogeny W.toAffine L.ellipticLatticeModel.toAffine,
      e.degree = 1 := by
  obtain ⟨τ, hτ⟩ := j_surjective W.j
  have hj : W.j = τ.periodPair.ellipticLatticeModel.j :=
    hτ.symm.trans τ.ellipticLatticeModel_j_periodPair.symm
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ hj
  exact ⟨τ.periodPair, variableChangeIsogeny C hC, degree_variableChangeIsogeny _ _⟩

#print axioms j_surjective
#print axioms period_model

end PrimeTwists.Hecke
