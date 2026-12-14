import ECReductions
import ECLineAction

/-!
# A separable CM-linear isogeny from a common tangent type

The operator φ ↦ b(θ)φ + φa(θ) − φ intertwines the two CM actions
by the quadratic equation for θ. For a common tangent type its effect
on the pulled-back differential is multiplication by the value of
2θ − 1. Thus we preserve separability away from the different, with no
division by two and no assumption on the characteristic.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Canonical.Domain}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (a : 𝓞 F.K →+* Endo W) (b : 𝓞 F.K →+* Endo V)

def cmLinear (φ : Hom W.toAffine V.toAffine) : Hom W.toAffine V.toAffine :=
  (b F.theta).comp φ + φ.comp (a F.theta) - φ

private theorem theta_commute (φ : Hom W.toAffine V.toAffine) :
    (b F.theta).comp (cmLinear (F := F) a b φ) =
      (cmLinear (F := F) a b φ).comp (a F.theta) := by
  rw [cmLinear, Hom.comp_sub, Hom.comp_add, Hom.sub_comp, Hom.add_comp,
    ← Hom.comp_assoc (b F.theta) (b F.theta), Hom.comp_assoc (b F.theta) φ, Hom.comp_assoc φ,
    ← Hom.mul_def, ← Hom.mul_def, quadratic_action (F := F) b, quadratic_action (F := F) a,
    Hom.sub_comp, Hom.comp_sub, ← zsmul_one, ← zsmul_one, Hom.zsmul_comp, Hom.comp_zsmul,
    Hom.one_def, Hom.one_def, Hom.id_comp, Hom.comp_id]
  abel

theorem cmLinear_intertwines (φ : Hom W.toAffine V.toAffine) (z : 𝓞 F.K) :
    (b z).comp (cmLinear (F := F) a b φ) =
      (cmLinear (F := F) a b φ).comp (a z) := by
  obtain ⟨x,rfl⟩ := F.order.symm.surjective z
  rw [← x.re_smul_add_im_smul, map_add, map_zsmul, map_zsmul, map_one, map_add,
    map_zsmul, map_zsmul, map_one, map_add, map_zsmul, map_zsmul, map_one]
  simp only [Hom.add_comp, Hom.comp_add, Hom.zsmul_comp, Hom.comp_zsmul, Hom.one_def,
    Hom.id_comp, Hom.comp_id]
  exact congrArg (fun y => x.re • cmLinear (F := F) a b φ + x.im • y)
    (theta_commute (F := F) a b φ)

theorem cmLinear_pullback (ht : (tangent W).comp a = (tangent V).comp b)
    (φ : Hom W.toAffine V.toAffine) :
    (cmLinear (F := F) a b φ).pullbackDifferential (invariantDifferential V.toAffine) =
      tangent W (a (2 * F.theta - 1)) •
        φ.pullbackDifferential (invariantDifferential V.toAffine) := by
  have he : tangent W (a F.theta) = tangent V (b F.theta) := DFunLike.congr_fun ht _
  obtain ⟨c,hc⟩ := φ.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  rw [cmLinear, Hom.pullbackDifferential_sub_invariantDifferential,
    Hom.pullbackDifferential_add_invariantDifferential, Hom.pullbackDifferential_comp,
    Hom.pullbackDifferential_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    tangent_spec V, map_smul, hc, map_smul, tangent_spec W, ← he, map_sub, map_mul,
    map_ofNat, map_one, map_sub, map_mul, map_ofNat, map_one, ← mul_smul, ← mul_smul,
    ← mul_smul, ← add_smul, ← sub_smul]
  congr 1
  ring

theorem linear_isogeny (ht : (tangent W).comp a = (tangent V).comp b)
    (hδ : tangent W (a (2 * F.theta - 1)) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hφ : Algebra.IsSeparable φ.fieldPullback.fieldRange W.toAffine.FunctionField) :
    ∃ ψ : Isogeny W.toAffine V.toAffine,
      Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField ∧
      Intertwines (F := F) a b ψ := by
  let u := cmLinear (F := F) a b (Hom.ofIsogeny φ)
  have hω : u.pullbackDifferential (invariantDifferential V.toAffine) ≠ 0 := by
    unfold u
    rw [cmLinear_pullback (F := F) a b ht, Hom.pullbackDifferential_ofIsogeny]
    exact smul_ne_zero hδ ((isSeparable_iff_pullbackDifferential_ne_zero φ).mp hφ)
  obtain ⟨ψ,hψ⟩ := u.eq_zero_or_exists_ofIsogeny.resolve_left (by
    intro hu
    rw [hu, Hom.pullbackDifferential_zero, LinearMap.zero_apply] at hω
    exact hω rfl)
  refine ⟨ψ, ?_, fun z => ?_⟩
  · rw [hψ, Hom.pullbackDifferential_ofIsogeny] at hω
    exact (isSeparable_iff_pullbackDifferential_ne_zero ψ).mpr hω
  · rw [← hψ]
    exact cmLinear_intertwines (F := F) a b _ z

#print axioms linear_isogeny

end PrimeTwists.Elliptic
