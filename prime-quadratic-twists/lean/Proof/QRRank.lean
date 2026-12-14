import PrimeTwists.Sah

/-!
# Detecting rank one by integral characters

A character nonzero on the given point has nonzero image in the integers.
If evaluation there detects every character, the kernel has only torsion.
-/

noncomputable section

namespace PrimeTwists.Descent

open scoped Classical WeierstrassCurve

theorem rank_one_of_coordinates (E : ShortCurve) (Y : E.model.toAffine.Point)
    (hY : addOrderOf Y = 0)
    (h : ∀ θ : E.model.toAffine.Point →+ ℤ, θ Y = 0 → ∀ W, θ W = 0) :
    E.rank = 1 := by
  obtain ⟨f, hf⟩ := Tate.integral_coordinate Y hY
  have hker : Module.rank ℤ (LinearMap.ker f) = 0 := by
    apply rank_eq_zero_iff.mpr
    intro W
    have hw : f W = 0 := LinearMap.mem_ker.mp W.property
    have ht : addOrderOf W.val ≠ 0 := by
      intro hW
      obtain ⟨g, hg⟩ := Tate.integral_coordinate W.val hW
      let θ := f Y • g - g Y • f
      have hz : θ Y = 0 := by simp [θ, mul_comm]
      have he : θ W = 0 := h θ.toAddMonoidHom hz W
      simp [θ, hw, hf, hg] at he
    refine ⟨(addOrderOf W.val : ℤ), by exact_mod_cast ht, ?_⟩
    apply Subtype.ext
    change (addOrderOf W.val : ℤ) • W.val = 0
    rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  have hr : Module.rank ℤ (LinearMap.range f) = 1 := by
    apply le_antisymm (f.range.rank_le.trans_eq (Module.rank_self ℤ))
    apply Cardinal.one_le_iff_ne_zero.mpr
    rw [Ne, Submodule.rank_eq_zero, LinearMap.range_eq_bot]
    intro hzero
    exact hf (by rw [hzero]; rfl)
  rw [ShortCurve.rank, ← f.rank_range_add_rank_ker, hker, hr, add_zero]

#print axioms rank_one_of_coordinates

end PrimeTwists.Descent
