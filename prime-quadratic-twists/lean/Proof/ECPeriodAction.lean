import ECPeriodHom
import ECPeriodIndex

/-!
# Complex multiplication on an ideal lattice

Multiplication by each algebraic integer preserves the lattice, hence
acts by an algebraic endomorphism. The uniformization is surjective,
so the ring identities follow by evaluating on complex arguments.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize

open Canonical Complex TauCeti Isogeny
open scoped Classical WeierstrassCurve NumberField

variable {F : Domain} {ι : F.K →ₐ[ℚ] ℂ} {A : F.A} {L M : PeriodPair}

/-- Morphisms of period curves are determined by their values on the uniformization. -/
theorem period_ext {f g : Hom L.ellipticLatticeModel.toAffine M.ellipticLatticeModel.toAffine}
    (h : ∀ z : ℂ, f.pointMap (L.weierstrassPoint z) = g.pointMap (L.weierstrassPoint z)) :
    f = g := by
  apply Hom.ext_pointMap
  intro P
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  exact h z

private theorem period_endo (hL : Presents ι A L) (z : 𝓞 F.K) :
    ∃ f : Endo L.ellipticLatticeModel,
      (∀ w : ℂ, f.pointMap (L.weierstrassPoint w) = L.weierstrassPoint (ι (z : F.K) * w)) ∧
      tangent L.ellipticLatticeModel f = ι (z : F.K) := by
  by_cases hz : ι (z : F.K) = 0
  · exact ⟨0, fun w => by rw [Hom.zero_pointMap, hz, zero_mul, L.weierstrassPoint_zero],
      by rw [map_zero, hz]⟩
  obtain ⟨e, _, hp, ht⟩ := period_hom L L (Units.mk0 _ hz) (hL.stable z)
  refine ⟨Hom.ofIsogeny e, hp, ?_⟩
  apply (Hom.ofIsogeny e).existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique
    (tangent_spec L.ellipticLatticeModel _)
  rw [Hom.pullbackDifferential_ofIsogeny]
  exact ht

private theorem period_ring (hL : Presents ι A L) :
    ∃ f : 𝓞 F.K →+* Endo L.ellipticLatticeModel,
      (∀ z w, (f z).pointMap (L.weierstrassPoint w) = L.weierstrassPoint (ι (z : F.K) * w)) ∧
      ∀ z, tangent L.ellipticLatticeModel (f z) = ι (z : F.K) := by
  choose f hp ht using period_endo hL
  let j := ι.toRingHom.comp (algebraMap (𝓞 F.K) F.K)
  change ∀ z w, (f z).pointMap (L.weierstrassPoint w) = L.weierstrassPoint (j z * w) at hp
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    hp, ht⟩
  · apply period_ext
    intro w
    rw [hp, map_one, one_mul, Hom.one_def, Hom.id_pointMap]
  · intro x y
    apply period_ext
    intro w
    rw [hp, map_mul, mul_assoc, Hom.mul_def, Hom.comp_pointMap, hp, hp]
  · apply period_ext
    intro w
    rw [hp, map_zero, zero_mul, L.weierstrassPoint_zero, Hom.zero_pointMap]
  · intro x y
    apply period_ext
    intro w
    rw [hp, map_add, add_mul, L.weierstrassPoint_add, Hom.add_pointMap, hp, hp]

/-- The CM action induced by multiplication on the ideal. -/
def periodAction (hL : Presents ι A L) : 𝓞 F.K →+* Endo L.ellipticLatticeModel :=
  (period_ring hL).choose

theorem periodAction_eval (hL : Presents ι A L) (z : 𝓞 F.K) (w : ℂ) :
    (periodAction hL z).pointMap (L.weierstrassPoint w) =
      L.weierstrassPoint (ι (z : F.K) * w) :=
  (period_ring hL).choose_spec.1 z w

theorem periodAction_tangent (hL : Presents ι A L) (z : 𝓞 F.K) :
    tangent L.ellipticLatticeModel (periodAction hL z) = ι (z : F.K) :=
  (period_ring hL).choose_spec.2 z

#print axioms period_ext
#print axioms periodAction_eval
#print axioms periodAction_tangent

end PrimeTwists.Elliptic.Specialize
