import ECPeriodAction

/-!
# The complex family attached to ideal representatives

The scaled inclusion has degree the norm of the ideal. Its scalar commutes
with the CM action. For a nonzero element of the ideal, division by the
inclusion scalar induces the required isogeny in the opposite direction.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize

open Canonical Complex TauCeti Isogeny
open scoped Classical WeierstrassCurve NumberField

/-- Restriction of a characteristic-zero embedding to the ring of integers. -/
def cmType {F : Canonical.Domain} {K : Type} [Field K] [CharZero K] (ι : F.K →ₐ[ℚ] K) :
    𝓞 F.K →+* K :=
  ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)

/-- The analytic CM family for the chosen representatives and their period pairs. -/
def periods {F : Domain} (ι : F.K →ₐ[ℚ] ℂ) (A : F.Pic → F.A)
    (hc : ∀ i, ClassGroup.mk0 (A i) = i) (L : F.Pic → PeriodPair)
    (hL : ∀ i, Presents ι (A i) (L i)) : Family ℂ F (cmType ι) where
  W i := (L i).ellipticLatticeModel
  action i := periodAction (hL i)
  type i := RingHom.ext (periodAction_tangent (hL i))
  inclusion I i j hij := by
    have h : ClassGroup.mk0 (A j) = ClassGroup.mk0 I * ClassGroup.mk0 (A i) := by
      rw [hc, hc, hij]
    obtain ⟨u, hu, hn, hf⟩ := period_index (hL j) (hL i) I h
    obtain ⟨e, he, hp, _⟩ := period_hom (L j) (L i) u
      (fun w hw => hu ((PeriodPair.mul_mem_lattice_smul_iff _ _).mpr hw))
    refine ⟨e, he.trans hn, ?_, ?_⟩
    · intro z
      apply period_ext
      intro w
      rw [Hom.comp_pointMap, Hom.comp_pointMap, hp, periodAction_eval, periodAction_eval,
        hp, mul_left_comm]
    · intro z hz hz₀
      have hne := (map_ne_zero_iff ι ι.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hz₀)
      obtain ⟨d, _, hq, _⟩ := period_hom (L i) (L j) (Units.mk0 _ (div_ne_zero hne u.ne_zero))
        (hf z hz)
      refine ⟨d, ?_⟩
      apply period_ext
      intro w
      rw [periodAction_eval, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hp, hq,
        Units.val_mk0, ← mul_assoc, div_mul_cancel₀ _ u.ne_zero]

#print axioms cmType
#print axioms periods

end PrimeTwists.Elliptic.Specialize
