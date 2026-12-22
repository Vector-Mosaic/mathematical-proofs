import SelmerKummerLift
import SelmerKummerRestriction

/-!
# The standard local Kummer images in continuous cohomology

For each characteristic-zero field F, test any global two-torsion
cocycle against the actual connecting homomorphism on E(F)/2E(F).
In particular the test is applied before taking the subgroup of
everywhere soluble cocycles or quotienting by global coboundaries.
-/
noncomputable section
open scoped Classical WeierstrassCurve
open TauCeti TauCeti.ContCohomology WeierstrassCurve
namespace TwoMarked.Selmer
open Descent KummerComparison

variable (F : Type) [Field F] [CharZero F]
    {x : Label} (hd : (model x).Δ ≠ 0) {c : Cochain x} (hc : c ∈ cocycles x)

include hd in
theorem exists_half (P : Points x F) :
    ∃ Q : Points x (AlgebraicClosure F), Q + Q = geo F x P := by
  let := elliptic hd
  let W := (curve x)⁄F
  obtain ⟨V,hV⟩ := (W.kummerShortExact 2 (twoUnit F)).proj_surjective
    (W.basePointCoeff (toLocal F x P))
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply,two_nsmul] at hV
  obtain ⟨Q,rfl⟩ := (coeff_bijective F x).2 V
  refine ⟨Q,(coeff_bijective F x).1 ?_⟩
  rw [map_add,localCoeff_geo]
  exact hV

theorem representsKummer_iff_class (P : Points x F) :
    letI := elliptic hd
    RepresentsKummer F c P ↔ restrictedClass F hc =
      ((curve x)⁄F).kummerClassMap 2 (twoUnit F) (mk2 (toLocal F x P)) := by
  let := elliptic hd
  obtain ⟨Q,hQ⟩ := exists_half F hd P
  have hQ' : 2 • localCoeff F x Q = ((curve x)⁄F).basePointCoeff (toLocal F x P) := by
    rw [two_nsmul,← map_add,hQ,localCoeff_geo]
  rw [representsKummer_half_iff F hQ,mk2,QuotientAddGroup.mk'_apply,
    WeierstrassCurve.kummerClassMap_mk,WeierstrassCurve.kummerMap_eq_H1pi _ hQ',restrictedClass,
    torsionRes_eq_explicitMap1,H1pi,QuotientAddGroup.mk'_apply,explicitMap1_mk]
  rw [H1pi,QuotientAddGroup.mk'_apply,← sub_eq_zero,← QuotientAddGroup.mk_sub,
    H1pi_eq_zero_iff,mem_B1_iff]
  have compare (T : Points x (AlgebraicClosure F)) (g : AbsoluteGaloisGroup F) (τ : LocalGroup F)
      (hτ : ∀ t, (localBridge F).lift (τ t) = g ((localBridge F).lift t)) :
      (push F x (c (restrict F τ)) - (localAct F x τ Q - Q) = localAct F x τ T - T) ↔
        g • localCoeff F x T - localCoeff F x T =
          (curve x).pointCoeffBaseChange (placeMap (localBridge F))
            (globalPoint x (c (toG (absoluteGaloisGroupMap (placeMap (localBridge F)) g)))) -
              (g • localCoeff F x Q - localCoeff F x Q) := by
    rw [← (coeff_bijective F x).1.eq_iff,map_sub,map_sub,map_sub,
      action_eq F g τ hτ,coeff_push,coeff_act F Q g τ hτ,coeff_act F T g τ hτ,eq_comm]
  constructor
  · rintro ⟨T,hT,h⟩
    have ht : 2 • localCoeff F x T = 0 := by rw [two_nsmul,← map_add,hT,map_zero]
    refine ⟨⟨localCoeff F x T,AddSubgroup.torsionBy.nsmul_iff.mpr ht⟩,fun g => ?_⟩
    obtain ⟨τ,hτ⟩ := (localBridge F).compat g
    exact Subtype.ext ((compare T g τ hτ).mp (h τ))
  · rintro ⟨U,hU⟩
    obtain ⟨T,hT⟩ := (coeff_bijective F x).2 U.val
    refine ⟨T,(coeff_bijective F x).1 ?_,fun τ => ?_⟩
    · rw [map_add,hT,map_zero,← two_nsmul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp U.property
    · obtain ⟨g,hg⟩ := lifted F τ
      apply (compare T g τ hg).mpr
      rw [hT]
      exact congrArg Subtype.val (hU g)

theorem trivialAt_iff_kummer_image :
    letI := elliptic hd
    c ∈ trivialAt F x ↔
      restrictedClass F hc ∈ (((curve x)⁄F).kummerClassMap 2 (twoUnit F)).range := by
  let := elliptic hd
  rw [trivialAt_iff_exists_kummer F hc]
  constructor
  · rintro ⟨P,hP⟩
    exact ⟨_,((representsKummer_iff_class F hd hc P).mp hP).symm⟩
  · rintro ⟨d,hd'⟩
    obtain ⟨P,rfl⟩ := (QuotientAddGroup.mk'_surjective _) d
    obtain ⟨P,rfl⟩ := (toLocal F x).surjective P
    exact ⟨P,(representsKummer_iff_class F hd hc P).mpr hd'.symm⟩

/-- The subgroup used in the count imposes the Kummer image at the
real place and at every rational prime. -/
theorem everywhere_iff_kummer_images :
    letI := elliptic hd
    c ∈ everywhere x ↔
      restrictedClass ℝ hc ∈ (((curve x)⁄ℝ).kummerClassMap 2 (twoUnit ℝ)).range ∧
      ∀ (p : ℕ) [Fact p.Prime], restrictedClass ℚ_[p] hc ∈
        (((curve x)⁄ℚ_[p]).kummerClassMap 2 (twoUnit ℚ_[p])).range := by
  let := elliptic hd
  rw [everywhere,AddSubgroup.mem_inf,AddSubgroup.mem_inf,AddSubgroup.mem_iInf,
    ← trivialAt_iff_kummer_image ℝ hd hc]
  constructor
  · rintro ⟨⟨_,hℝ⟩,hp⟩
    exact ⟨hℝ,fun p h => (trivialAt_iff_kummer_image ℚ_[p] hd hc).mp (hp ⟨p,h.out⟩)⟩
  · rintro ⟨hℝ,hp⟩
    refine ⟨⟨hc,hℝ⟩,fun p => ?_⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact (trivialAt_iff_kummer_image ℚ_[p.val] hd hc).mpr (hp p.val)

end TwoMarked.Selmer
#print axioms TwoMarked.Selmer.representsKummer_iff_class
#print axioms TwoMarked.Selmer.trivialAt_iff_kummer_image
#print axioms TwoMarked.Selmer.everywhere_iff_kummer_images
