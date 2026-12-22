import GluePacket
import JacobianTranslate

/-! # Transport a regular section by a fixed group element

The change does not touch the label. The transverse derivative and
the right inverse to the label derivative transform equivariantly.
-/

noncomputable section
open Matrix TwoMarked.Orbit TwoMarked.Jacobian
namespace TwoMarked.Glue.Packet

variable {F : Type} [NontriviallyNormedField F]

theorem packed_action [CompleteSpace F] (v : G' F) (x : V F) :
    packedAct v.val x = pack (v • pack.symm x) := rfl

theorem label_point (g : G F) (A : Mat F) :
    invariant (pack (g • A)) = invariant (pack A) := by
  obtain ⟨v,rfl⟩ := project_surjective g
  rw [invariant_pack, invariant_pack, project_smul, G'.smul_def,label_invariant v.property]

theorem scale_injective [CompleteSpace F] {m : F} (hm : m ≠ 0) : Function.Injective (scale m) := by
  intro a b h
  have he (i) := congrFun h i
  change ∀ i : Fin 4, (Matrix.diagonal ![m,m^3,m^2,m^2] *ᵥ a) i =
    (Matrix.diagonal ![m,m^3,m^2,m^2] *ᵥ b) i at he
  simp only [Matrix.mulVec_diagonal] at he
  funext i
  exact mul_left_cancel₀ (show ![m,m^3,m^2,m^2] i ≠ 0 from by
    fin_cases i <;> simp [hm]) (he i)

theorem differential (v : G' F) (B A : Mat F) :
    dp (pack (v • B)) (pack (v • A)) = dp (pack B) (pack A) := by
  have h := deriv_invariant (transform v.val B) (transform v.val A)
  have e (t : F) : transform v.val B + t • transform v.val A =
      transform v.val (B + t • A) := by
    change action v.val _ + t • action v.val _ = action v.val _
    rw [map_add,map_smul]
  simp_rw [e,label_invariant v.property] at h
  exact h.unique (deriv_invariant B A)

theorem regular_point [CompleteSpace F] (v : G' F) {B : Mat F} (hB : Jacobian.Regular B) :
    Jacobian.Regular (v • B) := by
  obtain ⟨hj,R,hR⟩ := hB
  constructor
  · intro W
    let U : Fin 4 → Mat F := fun i => v⁻¹ • W i
    have hw : transform v.val ∘ U = W := funext fun i => smul_inv_smul v (W i)
    have he : projection (v • B) * rows W = projection B * rows U := by
      ext i j
      apply (proj_eval (v • B) W i j).trans
      apply Eq.trans _ (proj_eval B U i j).symm
      have hh := differential v B (U j)
      rw [show v • U j = W j from smul_inv_smul v _] at hh
      exact congrFun hh i
    rw [he,G'.smul_def,← hw,jac_transport (v.property.trans_ne one_ne_zero), v.property,
      one_pow, one_mul,hj]
  · refine ⟨(packedAct v.val).comp R,fun a => ?_⟩
    rw [ContinuousLinearMap.comp_apply,packed_action,differential,
      LinearEquiv.apply_symm_apply, hR]

end TwoMarked.Glue.Packet

