import ECReductions

/-!
# Scaling and index for ideal lattices
-/

namespace PrimeTwists.Elliptic.Specialize
open Canonical
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors

/-- Choose a homothety taking the representative of the product class to the product ideal. -/
theorem ideal_scale {F : Domain} (I A J : F.A)
    (h : ClassGroup.mk0 J = ClassGroup.mk0 I * ClassGroup.mk0 A) :
    ∃ u : F.Kˣ, ∀ z : F.K, (∃ a ∈ J.val, (u : F.K) * (a : F.K) = z) ↔
      ∃ b ∈ (I * A).val, (b : F.K) = z := by
  rw [← map_mul] at h
  obtain ⟨u, hu, he⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring F.K).mp h
  refine ⟨Units.mk0 u hu, fun z => ?_⟩
  change _ ↔ ∃ b ∈ (I * A).val, algebraMap (𝓞 F.K) F.K b = z
  rw [← FractionalIdeal.mem_coeIdeal (𝓞 F.K)⁰, ← he, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, FractionalIdeal.mem_coeIdeal_of_mem _ ha, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    exact ⟨a, ha, rfl⟩

/-- The index of the product in the second factor is the absolute norm of the first. -/
theorem ideal_index {F : Domain} (I A : F.A) :
    (I * A).val.toAddSubgroup.relIndex A.val.toAddSubgroup = Ideal.absNorm I.val := by
  have h : (I * A).val.toAddSubgroup ≤ A.val.toAddSubgroup :=
    show I.val * A.val ≤ A.val from Ideal.mul_le_right
  have he := AddSubgroup.relIndex_mul_index h
  rw [← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index] at he
  exact mul_right_cancel₀ (Ideal.absNorm_ne_zero_of_nonZeroDivisors A)
    (he.trans (map_mul Ideal.absNorm I.val A.val))

#print axioms ideal_scale
#print axioms ideal_index

end PrimeTwists.Elliptic.Specialize
