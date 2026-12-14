import ECIdealPeriods
import ECIdealScale
import ECPeriodScale

/-!
# Indices of the complex period lattices of ideal classes

A homothety takes the lattice of a representative of the product class
to the lattice of the product ideal. The embedding of algebraic integers
in the complex numbers preserves the relative index.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize

open Canonical Complex
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

variable {F : Domain} {ι : F.K →ₐ[ℚ] ℂ} {A J : F.A} {L M : PeriodPair}

/-- The period lattice is exactly the embedded ideal. -/
def Presents (ι : F.K →ₐ[ℚ] ℂ) (A : F.A) (L : PeriodPair) : Prop :=
  ∀ z : ℂ, z ∈ L.lattice ↔ ∃ a ∈ A.val, ι (a : F.K) = z

theorem Presents.stable (hL : Presents ι J L) (z : 𝓞 F.K) :
    ∀ w ∈ L.lattice, ι (z : F.K) * w ∈ L.lattice := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := (hL w).mp hw
  exact (hL _).mpr ⟨z * a, J.val.mul_mem_left z ha, map_mul ι (z : F.K) (a : F.K)⟩

private theorem Presents.image (hL : Presents ι J L) :
    L.lattice.toAddSubgroup =
      J.val.toAddSubgroup.map (ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)).toAddMonoidHom := by
  ext z
  exact hL z

/-- The class relation yields an inclusion of index the norm of I. Every z in I
induces a map in the opposite direction whose composite is multiplication by z. -/
theorem period_index (hL : Presents ι J L) (hM : Presents ι A M) (I : F.A)
    (h : ClassGroup.mk0 J = ClassGroup.mk0 I * ClassGroup.mk0 A) :
    ∃ u : ℂˣ, (u • L).lattice ≤ M.lattice ∧
      (u • L).lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = Ideal.absNorm I.val ∧
      ∀ z ∈ I.val, ∀ w ∈ M.lattice, (ι (z : F.K) / (u : ℂ)) * w ∈ L.lattice := by
  obtain ⟨v, hv⟩ := ideal_scale (F := F) I A J h
  let u := Units.map ι.toMonoidHom v
  have hu : Presents ι (I * A) (u • L) := by
    intro z
    rw [mem_scaled]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (hL _).mp hw
      obtain ⟨b, hb, he⟩ := (hv _).mp ⟨a, ha, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [he, map_mul]
      rfl
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, he⟩ := (hv _).mpr ⟨b, hb, rfl⟩
      refine ⟨_, (hL _).mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [← he, map_mul]
      rfl
  refine ⟨u, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := (hu w).mp hw
    exact (hM _).mpr ⟨a, Ideal.mul_le_right (I := I.val) ha, rfl⟩
  · rw [hu.image, hM.image, AddSubgroup.relIndex_map_map_of_injective,
      ideal_index (F := F) I A]
    exact ι.injective.comp NumberField.RingOfIntegers.coe_injective
  · intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := (hM w).mp hw
    rw [← PeriodPair.mul_mem_lattice_smul_iff L u, ← mul_assoc, mul_div_cancel₀ _ u.ne_zero]
    exact (hu _).mpr ⟨z * a, Ideal.mul_mem_mul hz ha, map_mul ι (z : F.K) (a : F.K)⟩

#print axioms Presents.stable
#print axioms period_index

end PrimeTwists.Elliptic.Specialize
