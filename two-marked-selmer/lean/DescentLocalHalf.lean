import DescentGeometric

/-!
# Agreement of local half representatives with localization

For the originally selected embedding into the local algebraic closure,
show that a local splitting by a point Q gives the class of 2Q. In
particular strictness means there is a splitting by a two-torsion point.
-/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.ContCohomology
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent
variable (F : Type) [Field F] [CharZero F] {x : Label}

theorem local_eq (x : Label) : (model x)⁄F = (curve x)⁄F := by
  change (model x).map (algebraMap ℤ F) =
    ((model x).map (algebraMap ℤ ℚ)).map (algebraMap ℚ F)
  rw [WeierstrassCurve.map_map]
  exact congrArg (model x).map (RingHom.ext_int _ _)

def toLocal (x : Label) : Points x F ≃+ Local F x := pointCast (local_eq F x)

def emb : AlgebraicClosure F →+* SeparableClosure F := (localBridge F).lift.toRingHom

theorem extend_base (S : Type) [Field S] [CharZero S] [Algebra F S] [IsAlgClosed S] (a : F) :
    (extend F F S).lift (algebraMap F (AlgebraicClosure F) a) = algebraMap F S a := by
  let : Algebra F S := ((algebraMap F S).comp (algebraMap F F)).toAlgebra
  let i : AlgebraicClosure F →ₐ[F] S := IsAlgClosed.lift
  exact i.commutes a

theorem emb_base (a : F) :
    emb F (algebraMap F (AlgebraicClosure F) a) = algebraMap F (SeparableClosure F) a :=
  extend_base F _ a

def localCoeff (x : Label) :
    Points x (AlgebraicClosure F) →+ ((curve x)⁄F).PointCoeff :=
  (localPoint x F).toAddMonoidHom.comp (along x (emb F))

theorem localCoeff_geo (P : Points x F) :
    localCoeff F x (geo F x P) = ((curve x)⁄F).basePointCoeff (toLocal F x P) := by
  rcases P with _|⟨a,b,h⟩
  · rw [← Point.zero_def,map_zero,map_zero,map_zero,map_zero]
  obtain ⟨_,h₁⟩ := pointCast_some (local_eq F x) h
  rw [toLocal,h₁,basePointCoeff_some,localCoeff,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,geo,Point.map_some]
  obtain ⟨h',ha⟩ := along_some x (emb F)
    (((model x).toAffine.baseChange_nonsingular
      (Algebra.ofId F (AlgebraicClosure F)).injective a b).mpr h)
  obtain ⟨_,h₂⟩ := localPoint_some (L := F) x h'
  rw [ha,h₂]
  apply congrArg ((curve x)⁄F).pointCoeffEquiv
  erw [Point.some.injEq]
  exact ⟨emb_base F a,emb_base F b⟩

theorem coeff_act (Q : Points x (AlgebraicClosure F)) (g : AbsoluteGaloisGroup F)
    (τ : LocalGroup F) (h : ∀ t, (localBridge F).lift (τ t) = g ((localBridge F).lift t)) :
    localCoeff F x (localAct F x τ Q) = g • localCoeff F x Q := by
  rw [localCoeff,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,← localPoint_act]
  apply congrArg (localPoint x F)
  rcases Q with _ | ⟨a,b,ha⟩
  · rfl
  simp only [along,localAct,Point.map_some,Point.some.injEq]
  exact ⟨h a,h b⟩

theorem coeff_push (P : Points x K) :
    localCoeff F x (push F x P) =
      (curve x).pointCoeffBaseChange (placeMap (localBridge F)) (globalPoint x P) := by
  rw [← localPoint_image,localCoeff,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  apply congrArg (localPoint x F)
  rcases P with _ | ⟨a,b,h⟩ <;> rfl

theorem coeff_localLift {z : everywhere x} {Q : Points x (AlgebraicClosure F)}
    (hz : LocalLift F z Q) (g : AbsoluteGaloisGroup F) :
    (curve x).pointCoeffBaseChange (placeMap (localBridge F))
      (globalPoint x (z.val (toG (absoluteGaloisGroupMap (placeMap (localBridge F)) g)))) =
    g • localCoeff F x Q - localCoeff F x Q := by
  obtain ⟨τ,hτ⟩ := (localBridge F).compat g
  have he : toG (absoluteGaloisGroupMap (placeMap (localBridge F)) g) = restrict F τ := by
    apply AlgEquiv.ext
    intro a
    apply (localBridge F).ring.injective
    rw [placeMap_act]
    change g ((localBridge F).lift (embedding F a)) =
      (localBridge F).lift (embedding F (restrict F τ a))
    rw [restrict_apply,hτ]
  rw [he,← coeff_push,hz τ,map_sub,coeff_act F Q g τ hτ]

theorem localize_half (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)
    {P : Points x F} {Q : Points x (AlgebraicClosure F)} {z : everywhere x}
    (hQ : Q+Q = geo F x P) (hz : LocalLift F z Q) :
    localize F hΔ hv (QuotientAddGroup.mk z) = mk2 (toLocal F x P) := by
  let := elliptic hΔ
  have hh : 2 • localCoeff F x Q = ((curve x)⁄F).basePointCoeff (toLocal F x P) := by
    rw [two_nsmul,← map_add,hQ,localCoeff_geo]
  apply ((curve x)⁄F).kummerClassMap_injective 2 (twoUnit F)
  rw [localize_commutes,restrictH_mk,mk2,QuotientAddGroup.mk'_apply,
    WeierstrassCurve.kummerClassMap_mk,kummerMap_eq_H1pi _ hh,
    asClass,AddMonoidHom.comp_apply,torsionRes_eq_explicitMap1,H1pi,
    QuotientAddGroup.mk'_apply,explicitMap1_mk,H1pi,QuotientAddGroup.mk'_apply]
  apply congrArg (QuotientAddGroup.mk)
  apply Subtype.ext
  funext g
  apply Subtype.ext
  exact coeff_localLift F hz g

theorem strict_iff_geometric (hΔ : (model x).Δ ≠ 0) (hv : LocallyTrivial x F)
    (z : everywhere x) :
    localize F hΔ hv (QuotientAddGroup.mk z) = 0 ↔
      ∃ T : Points x (AlgebraicClosure F), T+T=0 ∧ LocalLift F z T := by
  constructor
  · intro he
    obtain ⟨P,Q,hQ,hz⟩ := local_half F z hv
    rw [localize_half F hΔ hv hQ hz,mk2_zero] at he
    obtain ⟨u,hu⟩ := he
    obtain ⟨R,rfl⟩ := (toLocal F x).surjective u
    rw [← map_add,(toLocal F x).injective.eq_iff] at hu
    obtain ⟨ht,hl⟩ := shift_local F hQ hz (-R)
    rw [← neg_add,hu,add_neg_cancel,map_zero] at ht
    exact ⟨_,ht,hl⟩
  · rintro ⟨T,hT,hz⟩
    have he : T+T = geo F x 0 := by rw [map_zero,hT]
    rw [localize_half F hΔ hv he hz,map_zero,map_zero]

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.localize_half
#print axioms TwoMarked.Selmer.Descent.strict_iff_geometric
