import FCBase
import ECPeriodIndex

/-!
# Period inclusions for complementary ideals

For I I′ = (N), the class relation gives a scaled lattice of index N in M.
The embedded product I A lies inside that lattice and has the same index,
so the two coincide. The conditions I z ⊆ L and I′ w ⊆ M then give the
two kernel conditions for the projection and its dual.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Canonical Complex Elliptic.Specialize
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

variable {F : Domain} {ι : F.K →ₐ[ℚ] ℂ} {A J I I' : F.A} {L M : PeriodPair} {z w : ℂ}

/-- The index forces the scaled lattice to present the full product ideal. -/
private theorem presents_product (hM : Presents ι A M) (I : F.A)
    (hle : L.lattice ≤ M.lattice)
    (hi : L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = Ideal.absNorm I.val)
    (hm : ∀ a ∈ I.val, ∀ x ∈ M.lattice, ι (a : F.K) * x ∈ L.lattice) :
    Presents ι (I * A) L := by
  let f := (ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)).toAddMonoidHom
  let S := (I * A).val.toAddSubgroup.map f
  have hS : S ≤ L.lattice.toAddSubgroup := by
    rintro _ ⟨c, hc, rfl⟩
    change ι (c : F.K) ∈ L.lattice
    change c ∈ I.val * A.val at hc
    refine Submodule.mul_induction_on (C := fun c : 𝓞 F.K => ι (c : F.K) ∈ L.lattice) hc ?_ ?_
    · intro a ha b hb
      change ι ((a : F.K) * (b : F.K)) ∈ _
      rw [map_mul]
      exact hm a ha _ ((hM _).mpr ⟨b, hb, rfl⟩)
    · intro a b ha hb
      change ι ((a : F.K) + (b : F.K)) ∈ _
      rw [map_add]
      exact L.lattice.add_mem ha hb
  have hidx : S.relIndex M.lattice.toAddSubgroup = Ideal.absNorm I.val := by
    have he : M.lattice.toAddSubgroup = A.val.toAddSubgroup.map f := by
      ext x
      exact hM x
    rw [he, AddSubgroup.relIndex_map_map_of_injective _ _
      (show Function.Injective f from ι.injective.comp NumberField.RingOfIntegers.coe_injective)]
    exact ideal_index (F := F) I A
  have he : L.lattice.toAddSubgroup ≤ S := by
    apply AddSubgroup.relIndex_eq_one.mp
    apply mul_right_cancel₀ (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    rw [one_mul, ← hi, AddSubgroup.relIndex_mul_relIndex _ _ _ hS hle, hidx, hi]
  intro x
  exact ⟨fun hx => he hx, fun hx => hS hx⟩

/-- Transfer an iterated product condition to multiplication by the norm. -/
private theorem norm_mul_mem (hmul : I.val * I'.val =
    Ideal.span {(Ideal.absNorm I.val : 𝓞 F.K)})
    (hm : ∀ a ∈ I.val, ∀ b ∈ I'.val, ι (a : F.K) * (ι (b : F.K) * w) ∈ M.lattice) :
    (Ideal.absNorm I.val : ℂ) * w ∈ M.lattice := by
  have aux (c : 𝓞 F.K) (hc : c ∈ I.val * I'.val) : ι (c : F.K) * w ∈ M.lattice := by
    refine Submodule.mul_induction_on (C := fun c : 𝓞 F.K => ι (c : F.K) * w ∈ M.lattice) hc ?_ ?_
    · intro a ha b hb
      change ι ((a : F.K) * (b : F.K)) * w ∈ _
      rw [map_mul, mul_assoc]
      exact hm a ha b hb
    · intro a b ha hb
      change ι ((a : F.K) + (b : F.K)) * w ∈ _
      rw [map_add, add_mul]
      exact M.lattice.add_mem ha hb
  have hn := aux (Ideal.absNorm I.val) (by rw [hmul]; exact Ideal.subset_span (by simp))
  simpa using hn

/-- Multiplying the product ideal by its complementary factor gives norm times A. -/
private theorem div_mul_mem (hM : Presents ι A M) (hP : Presents ι (I * A) L)
    (hmul : I.val * I'.val = Ideal.span {(Ideal.absNorm I.val : 𝓞 F.K)})
    {b : 𝓞 F.K} (hb : b ∈ I'.val) (hz : z ∈ L.lattice) :
    ι (b : F.K) * z / (Ideal.absNorm I.val : ℂ) ∈ M.lattice := by
  obtain ⟨c, hc, rfl⟩ := (hP _).mp hz
  have hbc : b * c ∈ I'.val * (I.val * A.val) := Ideal.mul_mem_mul hb hc
  rw [← mul_assoc, mul_comm I'.val, hmul, Ideal.mem_span_singleton_mul] at hbc
  obtain ⟨d, hd, he⟩ := hbc
  refine (hM _).mpr ⟨d, hd, ?_⟩
  have hn : (Ideal.absNorm I.val : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [eq_div_iff hn, mul_comm]
  simpa using congrArg (fun a : 𝓞 F.K => ι (a : F.K)) he

/-- One homothety gives the kernel conditions for the projection and its dual. -/
theorem period_dual (hL : Presents ι J L) (hM : Presents ι A M)
    (h : ClassGroup.mk0 J = ClassGroup.mk0 I * ClassGroup.mk0 A)
    (hmul : I.val * I'.val = Ideal.span {(Ideal.absNorm I.val : 𝓞 F.K)})
    (hz : ∀ a ∈ I.val, ι (a : F.K) * z ∈ L.lattice)
    (hw : ∀ b ∈ I'.val, ι (b : F.K) * w ∈ M.lattice) :
    ∃ u : ℂˣ, (u • L).lattice ≤ M.lattice ∧
      (u • L).lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup = Ideal.absNorm I.val ∧
      (u : ℂ) * z ∈ M.lattice ∧ (Ideal.absNorm I.val : ℂ) * w ∈ (u • L).lattice := by
  obtain ⟨u, hle, hi, hu⟩ := period_index hL hM I h
  have hmul' (a : 𝓞 F.K) (ha : a ∈ I.val) (y : ℂ) (hy : y ∈ M.lattice) :
      ι (a : F.K) * y ∈ (u • L).lattice := by
    have h₁ := (PeriodPair.mul_mem_lattice_smul_iff L u).mpr (hu a ha y hy)
    rwa [← mul_assoc, mul_div_cancel₀ _ u.ne_zero] at h₁
  refine ⟨u, hle, hi, ?_, norm_mul_mem hmul fun a ha b hb => hmul' a ha _ (hw b hb)⟩
  have hP := presents_product hM I hle hi hmul'
  have hn : (Ideal.absNorm I.val : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
  rw [← mul_div_cancel₀ ((u : ℂ) * z) hn]
  refine norm_mul_mem (ι := ι) hmul ?_
  intro a ha b hb
  have hc := (PeriodPair.mul_mem_lattice_smul_iff L u).mpr (hz a ha)
  convert div_mul_mem hM hP hmul hb hc using 1
  ring

#print axioms period_dual

end PrimeTwists.ModularMap
