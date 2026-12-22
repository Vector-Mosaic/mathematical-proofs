import DescentKummer

/-!
# The localization of a Selmer class as a point modulo doubling

Carry the *given* place condition to a separable closure. Exactness
gives a local point class, unique modulo doubles. Restriction of a
global Kummer class is the class of the same point over the local field.
-/

noncomputable section
open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

def LocallyTrivial (x : Label) (F : Type) [Field F] [CharZero F] : Prop :=
  ∀ z : everywhere x, z.val ∈ trivialAt F x

theorem padic (x : Label) (p : ℕ) [hp : Fact p.Prime] : LocallyTrivial x (Padic p) :=
  fun z => AddSubgroup.mem_iInf.mp (AddSubgroup.mem_inf.mp z.property).2 ⟨p,hp.out⟩

theorem real (x : Label) : LocallyTrivial x ℝ :=
  fun z => (AddSubgroup.mem_inf.mp (AddSubgroup.mem_inf.mp z.property).1).2

variable {x : Label}

section AnyField
variable (F : Type) [Field F] [CharZero F]

abbrev Local (x : Label) := ((curve x)⁄F).toAffine.Point

def localBridge := extend F F (SeparableClosure F)

def restrictH (x : Label) :
    Sel₂ x →+ H1 (AbsoluteGaloisGroup F) (((curve x)⁄F).TorsionCoeff 2) :=
  ((curve x).torsionRes (placeMap (localBridge F)) 2).comp (intoH x)

theorem restrictH_mk (z : everywhere x) :
    restrictH F x (QuotientAddGroup.mk z) =
      (curve x).torsionRes (placeMap (localBridge F)) 2 (asClass x z) := rfl

theorem local_range [(curve x).IsElliptic] (hv : LocallyTrivial x F) (c : Sel₂ x) :
    restrictH F x c ∈ (((curve x)⁄F).kummerClassMap 2 (twoUnit F)).range := by
  obtain ⟨z,rfl⟩ := (QuotientAddGroup.mk'_surjective _) c
  have h := vanishes (localBridge F) z (hv z)
  rw [pointRes_torsionCoeffIncl,← AddMonoidHom.mem_ker,← range_kummerMap _ _ (twoUnit F)] at h
  obtain ⟨P,hP⟩ := h
  exact ⟨QuotientAddGroup.mk P,hP⟩

def localize (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F) :
    Sel₂ x →+ Mod2 (Local F x) :=
  letI := elliptic hΔ
  factor _ (((curve x)⁄F).kummerClassMap_injective 2 (twoUnit F))
    (restrictH F x) (local_range F hv)

theorem localize_commutes (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F) (c : Sel₂ x) :
    letI := elliptic hΔ
    ((curve x)⁄F).kummerClassMap 2 (twoUnit F) (localize F hΔ hv c) = restrictH F x c := by
  let := elliptic hΔ
  exact factor_commutes _ _ _ _ _

theorem localize_kummer (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F) (P : Rational x) :
    localize F hΔ hv (kummer hΔ (mk2 P)) = mk2 ((curve x).toAffine.pointMap F P) := by
  let := elliptic hΔ
  apply ((curve x)⁄F).kummerClassMap_injective 2 (twoUnit F)
  rw [localize_commutes,restrictH,AddMonoidHom.comp_apply,kummer_commutes,
    mk2,mk2,QuotientAddGroup.mk'_apply,QuotientAddGroup.mk'_apply,
    WeierstrassCurve.kummerClassMap_mk,WeierstrassCurve.kummerClassMap_mk,
    WeierstrassCurve.torsionRes_kummerMap]

theorem localize_eq_zero_iff (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F) (c : Sel₂ x) :
    localize F hΔ hv c = 0 ↔ restrictH F x c = 0 := by
  let := elliptic hΔ
  rw [← localize_commutes F hΔ hv]
  exact (((curve x)⁄F).kummerClassMap_injective 2 (twoUnit F)).eq_iff' (map_zero _) |>.symm

theorem localize_eq_kummer_iff (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)
    (c : Sel₂ x) (P : Rational x) :
    localize F hΔ hv c = mk2 ((curve x).toAffine.pointMap F P) ↔
      restrictH F x (c - kummer hΔ (mk2 P)) = 0 := by
  rw [← localize_eq_zero_iff F hΔ hv,map_sub,localize_kummer,sub_eq_zero]

theorem localize_kummer_zero_iff (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)
    (P : Rational x) :
    localize F hΔ hv (kummer hΔ (mk2 P)) = 0 ↔
      ∃ Q : Local F x, Q + Q = (curve x).toAffine.pointMap F P := by
  rw [localize_kummer,mk2_zero]

end AnyField

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.localize_commutes
#print axioms TwoMarked.Selmer.Descent.localize_eq_kummer_iff
#print axioms TwoMarked.Selmer.Descent.localize_kummer_zero_iff
