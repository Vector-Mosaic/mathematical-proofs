import DescentLocalHalf

/-!
# Restriction before imposing any place conditions

The maps in this module take an arbitrary global two-torsion cocycle.
The local embedding is the same one used by `Selmer.trivialAt`. Over
characteristic zero it identifies the two local closures isomorphically.
-/
noncomputable section
open scoped Classical WeierstrassCurve
open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
namespace TwoMarked.Selmer
open Descent

variable {x : Label} {c : Cochain x}

def globalCocycle (hc : c ∈ cocycles x) :
    Z1 (AbsoluteGaloisGroup ℚ) ((curve x).TorsionCoeff 2) :=
  ⟨fun g => ⟨globalPoint x (c (toG g)), AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [two_nsmul,← map_add,hc.2.1,map_zero])⟩, by
      refine mem_Z1_iff.mpr ⟨?_, fun g h => ?_⟩
      · apply Continuous.subtype_mk
        have ht : Continuous toG := (absoluteGaloisGroupRestrictEquiv ℚ).symm.continuous
        exact ((hc.1.comp_continuous ht).comp (globalPoint x)).continuous
      · apply Subtype.ext
        change globalPoint x (c (toG (g*h))) = g • globalPoint x (c (toG h)) +
          globalPoint x (c (toG g))
        rw [map_mul,hc.2.2,map_add,globalPoint_act,add_comm]⟩

variable (F : Type) [Field F] [CharZero F]

def restrictedClass (hc : c ∈ cocycles x) :
    H1 (AbsoluteGaloisGroup F) (((curve x)⁄F).TorsionCoeff 2) :=
  (curve x).torsionRes (placeMap (localBridge F)) 2 (H1pi _ _ (globalCocycle hc))

theorem restrictedClass_mk (z : everywhere x) :
    restrictedClass F (isCocycle z) = restrictH F x (QuotientAddGroup.mk z) := rfl

namespace KummerComparison

def closureIso : AlgebraicClosure F ≃ₐ[F] SeparableClosure F :=
  let i : AlgebraicClosure F →ₐ[F] SeparableClosure F :=
    { emb F with commutes' := emb_base F }
  AlgEquiv.ofBijective i (AlgHom.normal_bijective F _ _ i)

theorem coeff_bijective (x : Label) : Function.Bijective (localCoeff F x) := by
  have hb : Function.Bijective (along x (emb F)) := by
    refine ⟨Point.map_injective _,fun P =>
      ⟨along x (closureIso F).symm.toRingEquiv.toRingHom P,?_⟩⟩
    rcases P with _|⟨a,b,h⟩
    · rfl
    simp only [along,Point.map_some,Point.some.injEq]
    exact ⟨(closureIso F).apply_symm_apply a,(closureIso F).apply_symm_apply b⟩
  exact (localPoint x F).bijective.comp hb

theorem lifted (τ : LocalGroup F) : ∃ g : AbsoluteGaloisGroup F,
    ∀ t, (localBridge F).lift (τ t) = g ((localBridge F).lift t) := by
  let i := closureIso F
  refine ⟨(i.symm.trans τ).trans i,fun t => ?_⟩
  change i (τ t) = i (τ (i.symm (i t)))
  rw [i.symm_apply_apply]

theorem action_eq (g : AbsoluteGaloisGroup F) (τ : LocalGroup F)
    (hτ : ∀ t, (localBridge F).lift (τ t) = g ((localBridge F).lift t)) :
    toG (absoluteGaloisGroupMap (placeMap (localBridge F)) g) = restrict F τ := by
  apply AlgEquiv.ext
  intro a
  apply (localBridge F).ring.injective
  rw [placeMap_act]
  change g ((localBridge F).lift (embedding F a)) =
    (localBridge F).lift (embedding F (restrict F τ a))
  rw [restrict_apply,hτ]

end KummerComparison
end TwoMarked.Selmer

#print axioms TwoMarked.Selmer.KummerComparison.coeff_bijective
#print axioms TwoMarked.Selmer.restrictedClass_mk
