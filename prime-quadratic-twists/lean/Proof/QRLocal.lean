import KDLocTest
import KDH1Size
import TauCeti.Algebra.Module.ZMod.Dual

/-!
# A bounded-coefficient relation between local Kummer images

Local Tate duality embeds the Kummer image into the dual of the quotient
by that image. The local Euler characteristic thus bounds its size by the
number of invariant torsion points. A lower bound on the order of the first
point's image bounds its index, which kills the second image modulo the first.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

section Finite

variable {A : Type*} [AddCommGroup A] [Finite A] {m : ℕ}

/-- An isotropic subgroup embeds into the character group of the quotient. -/
theorem isotropic_card_sq_le (hm : m ≠ 0) (B : A →+ A →+ ZMod m) (hB : Function.Injective B)
    (S : AddSubgroup A) (hS : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    Nat.card S ^ 2 ≤ Nat.card A := by
  have : NeZero m := ⟨hm⟩
  let f (x : S) : A ⧸ S →+ ZMod m :=
    QuotientAddGroup.lift S (B x.val) fun y hy =>
      AddMonoidHom.mem_ker.mpr (hS x.val x.property y hy)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply hB
    exact AddMonoidHom.ext fun z => DFunLike.congr_fun he (QuotientAddGroup.mk' S z)
  have ht (x : A) : m • x = 0 := by
    apply hB
    rw [map_nsmul, map_zero]
    ext z
    rw [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply]
    exact ZModModule.char_nsmul_eq_zero m _
  have ht' (u : A ⧸ S) : m • u = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective S u
    rw [← map_nsmul, ht, map_zero]
  have hc : Nat.card S ≤ S.index := by
    have he := natCard_addMonoidHom_zmod ht'
    have : Finite (A ⧸ S →+ ZMod m) := Nat.finite_of_card_ne_zero (he.trans_ne Nat.card_pos.ne')
    exact (Nat.card_le_card_of_injective f hi).trans_eq he
  rw [sq]
  exact (Nat.mul_le_mul_left _ hc).trans_eq S.card_mul_index

private theorem small_relation {D : Type*} [AddCommGroup D] (f : D →+ A) (Y W : D)
    (hm : 0 < m) (hc : Nat.card f.range ≤ 2 * m) (C : ℕ) (hC : C ≠ 0)
    (hy : m ∣ C * addOrderOf (f Y)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 * C ∧ ∃ b : ℤ, f (k • W + b • Y) = 0 := by
  let H := AddSubgroup.zmultiples (f.rangeRestrict Y)
  have ho : Nat.card H = addOrderOf (f Y) :=
    (Nat.card_zmultiples _).trans
      (addOrderOf_injective f.range.subtype f.range.subtype_injective (f.rangeRestrict Y)).symm
  have hp : m ≤ C * Nat.card H := by
    rw [ho]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hC) (addOrderOf_pos _)) hy
  refine ⟨H.index, AddSubgroup.index_pos, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hm
    calc
      H.index * m ≤ H.index * (C * Nat.card H) := Nat.mul_le_mul_left _ hp
      _ = C * (Nat.card H * H.index) := by ac_rfl
      _ = C * Nat.card f.range := by rw [H.card_mul_index]
      _ ≤ C * (2 * m) := Nat.mul_le_mul_left _ hc
      _ = 2 * C * m := by ac_rfl
  · obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp (H.nsmul_index_mem (f.rangeRestrict W))
    refine ⟨-b, ?_⟩
    change (f.rangeRestrict (H.index • W + -b • Y)).val = 0
    rw [map_add, map_nsmul, map_zsmul, neg_zsmul, hb, add_neg_cancel]
    rfl

end Finite

/-- For a torsion exponent prime to the residue characteristic, the local Kummer
image has at most as many elements as the group of invariant torsion points. -/
theorem adic_kummer_card_le (v : HeightOneSpectrum (𝓞 ℚ))
    (E : WeierstrassCurve (v.adicCompletion ℚ)) [E.IsElliptic] (m : ℕ) (hm : 0 < m)
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ m) :
    Nat.card (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range ≤
      Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion ℚ)) (E.TorsionCoeff m)) := by
  have hv : IsUnit (m : v.adicCompletion ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have := adic_h1_finite v E m hp
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← adic_h1_card v E m hp]
  apply isotropic_card_sq_le hm.ne' _ (E.localTateWeilPairing_bijective m hv).injective
  rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
  exact E.localTateWeilPairing_kummerMap_kummerMap_eq_zero m hv P Q

attribute [-instance] DivisionRing.toRatAlgebra in
section

/-- Two rational points have a local Kummer relation with a bounded positive
coefficient on W whenever the division test for Y gives a large order. -/
theorem local_dependence (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 0 < m) (Y W : E.toAffine.Point) (T : Tate.Points E)
    (hT : m • T = Tate.rational E Y) (v : HeightOneSpectrum (𝓞 ℚ))
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ m)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (σ : GQ) (hσ : σ ∈ Set.range (loc τ))
    (hσ2 : ∀ P : Tate.Points E, m • P = 0 → Tate.act E (σ * σ) P = P)
    (hfix : Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E σ P = P} ≤ 2 * m)
    (C : ℕ) (hC : C ≠ 0) (hord : m ∣ C * addOrderOf (Tate.act E (σ * σ) T - T)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 2 * C ∧ ∃ b : ℤ, E.torsionRes τ m
      (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit (k • W + b • Y)) = 0 := by
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have hv : IsUnit (m : v.adicCompletion ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have := adic_h1_finite v (E⁄(v.adicCompletion ℚ)) m hp
  let f := (E.torsionRes τ m).comp (E.kummerMap m hu)
  obtain ⟨g, rfl⟩ := hσ
  refine small_relation f Y W hm ?_ C hC ?_
  · let S := ((E⁄(v.adicCompletion ℚ)).kummerMap m hv).range
    have hs : f.range ≤ S := by
      rintro _ ⟨P, rfl⟩
      exact ⟨_, (E.torsionRes_kummerMap τ hu P).symm⟩
    calc
      Nat.card f.range ≤ Nat.card S :=
        Nat.card_le_card_of_injective (AddSubgroup.inclusion hs) (AddSubgroup.inclusion_injective hs)
      _ ≤ _ := (adic_kummer_card_le v (E⁄(v.adicCompletion ℚ)) m hm hp).trans
        ((h0_le_fixed E τ m hm g).trans hfix)
  · apply hord.trans
    apply Nat.mul_dvd_mul_left
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    have he := local_test E τ m hm Y T hT (fun _ => 0) (IsLocallyConstant.const _)
      (by intros; simp) (by intros; simp) (g * g)
      (by rw [map_mul]; exact hσ2) 0 (addOrderOf (f Y))
      (by rw [zero_zsmul, natCast_zsmul]; exact (addOrderOf_nsmul_eq_zero (f Y)).symm)
    rw [zero_zsmul, natCast_zsmul, map_mul] at he
    exact he.symm

#print axioms isotropic_card_sq_le
#print axioms adic_kummer_card_le
#print axioms local_dependence
end

end PrimeTwists.Descent
