import PrimeTwists.Tate
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology WeierstrassCurve
open scoped Classical WeierstrassCurve

attribute [-instance] DivisionRing.toRatAlgebra in
section

variable {F : Type} [Field F] [Algebra ℚ F]
  (E : WeierstrassCurve ℚ) (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)

/-- Extend a Galois automorphism from the separable closure to the algebraic closure. -/
def toGQ : AbsoluteGaloisGroup ℚ →* GQ :=
  (absoluteGaloisGroupRestrictEquiv ℚ).symm.toMulEquiv.toMonoidHom

theorem toGQ_continuous : Continuous toGQ :=
  (absoluteGaloisGroupRestrictEquiv ℚ).symm.continuous

/-- Restriction of Galois automorphisms through the selected local embedding. -/
def loc : AbsoluteGaloisGroup F →* GQ :=
  toGQ.comp (absoluteGaloisGroupMap τ).toMonoidHom

theorem loc_continuous : Continuous (loc τ) :=
  toGQ_continuous.comp (absoluteGaloisGroupMap τ).continuous

/-- In characteristic zero the natural inclusion of separable into algebraic closure
is an isomorphism. -/
def sepToAlg : SeparableClosure ℚ ≃ₐ[ℚ] Tate.K :=
  AlgEquiv.ofBijective (separableClosure ℚ Tate.K).val
    ⟨(separableClosure ℚ Tate.K).val.injective, fun x =>
      ⟨⟨x, Algebra.IsSeparable.isSeparable ℚ x⟩, rfl⟩⟩

theorem sepToAlg_act (g : AbsoluteGaloisGroup ℚ) (x : Tate.K) :
    sepToAlg.symm (toGQ g x) = g (sepToAlg.symm x) := by
  obtain ⟨y, rfl⟩ := sepToAlg.surjective x
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_eq]
  exact absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ g y

/-- Transport geometric points to the discrete coefficient group. -/
def globalPoint : Tate.Points E ≃+ E.PointCoeff :=
  (AddEquiv.ofBijective (Affine.Point.map (W' := E.toAffine) sepToAlg.symm.toAlgHom)
    ⟨Affine.Point.map_injective _, fun Q =>
      ⟨Affine.Point.map sepToAlg.toAlgHom Q, by
        rcases Q with _ | ⟨x,y,h⟩
        · rfl
        · simp only [Affine.Point.map_some]
          congr <;> exact sepToAlg.symm_apply_apply _⟩⟩).trans E.pointCoeffEquiv

theorem globalPoint_act (g : AbsoluteGaloisGroup ℚ) (P : Tate.Points E) :
    globalPoint E (Tate.act E (toGQ g) P) = g • globalPoint E P := by
  rcases P with _ | ⟨x,y,h⟩
  · rfl
  · change E.pointCoeffEquiv (Affine.Point.map sepToAlg.symm.toAlgHom
      (Affine.Point.map (toGQ g).toAlgHom (.some x y h))) = g •
        E.pointCoeffEquiv (Affine.Point.map sepToAlg.symm.toAlgHom (.some x y h))
    simp only [smul_pointCoeffEquiv, Affine.Point.map_some, AlgEquiv.coe_toAlgHom, sepToAlg_act]

theorem globalPoint_rational (R : E.toAffine.Point) :
    globalPoint E (Tate.rational E R) = E.basePointCoeff R := by
  change E.pointCoeffEquiv (Affine.Point.map sepToAlg.symm.toAlgHom
    (Affine.Point.baseChange ℚ Tate.K (W' := E) R)) = _
  refine (congrArg E.pointCoeffEquiv (Affine.Point.map_baseChange (W' := E) sepToAlg.symm.toAlgHom R)).trans ?_
  cases R <;> rfl

/-- Localization on the full group of geometric points. -/
def locPoint : Tate.Points E →+ (E⁄F).PointCoeff :=
  (E.pointCoeffBaseChange τ).comp (globalPoint E).toAddMonoidHom

theorem locPoint_act (g : AbsoluteGaloisGroup F) (P : Tate.Points E) :
    locPoint E τ (Tate.act E (loc τ g) P) = g • locPoint E τ P := by
  change E.pointCoeffBaseChange τ
    (globalPoint E (Tate.act E (toGQ (absoluteGaloisGroupMap τ g)) P)) = _
  rw [globalPoint_act, pointCoeffBaseChange_smul]
  rfl

theorem locPoint_rational [DecidableEq F] (R : E.toAffine.Point) :
    locPoint E τ (Tate.rational E R) = (E⁄F).basePointCoeff (E.toAffine.pointMap F R) := by
  change E.pointCoeffBaseChange τ (globalPoint E (Tate.rational E R)) = _
  rw [globalPoint_rational, pointCoeffBaseChange_basePointCoeff]

private theorem baseInjective : Function.Injective (E.pointCoeffBaseChange τ) := by
  simp only [pointCoeffBaseChange, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact (E⁄F).pointCoeffEquiv.injective.comp <| (AddEquiv.cast _).injective.comp <|
    (Affine.Point.map_injective _).comp E.pointCoeffEquiv.symm.injective

theorem locPoint_injective : Function.Injective (locPoint E τ) :=
  (baseInjective E τ).comp (globalPoint E).injective

/-- Localization identifies the full geometric m-torsion over the two closures. -/
theorem locPoint_torsion [E.IsElliptic] (m : ℕ) (hm : 0 < m)
    (Q : (E⁄F).PointCoeff) (hQ : m • Q = 0) :
    ∃ P : Tate.Points E, m • P = 0 ∧ locPoint E τ P = Q := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have hv : IsUnit (m : F) := by simpa using hu.map (algebraMap ℚ F)
  have hb : Function.Bijective (E.torsionCoeffBaseChange τ m) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro x y h
      exact Subtype.ext (baseInjective E τ (congrArg Subtype.val h))
    · rw [E.natCard_torsionCoeff hu, (E⁄F).natCard_torsionCoeff hv]
  obtain ⟨q,hq⟩ := hb.surjective ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩
  refine ⟨(globalPoint E).symm q, ?_, ?_⟩
  · rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp q.property, map_zero]
  · change E.pointCoeffBaseChange τ (globalPoint E ((globalPoint E).symm q)) = Q
    rw [AddEquiv.apply_symm_apply]
    exact congrArg Subtype.val hq

section Cocycle

variable (m : ℕ) (z : GQ → Tate.Points E) (hz : IsLocallyConstant z)
  (hc : ∀ x y, z (x * y) = z x + Tate.act E x (z y)) (ht : ∀ g, m • z g = 0)

/-- Convert a locally constant geometric cocycle to the torsion coefficient group. -/
def globalCocycle : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff m) :=
  ⟨fun g => ⟨globalPoint E (z (toGQ g)), AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← map_nsmul, ht, map_zero])⟩, by
    refine mem_Z1_iff.mpr ⟨?_, fun g g' => ?_⟩
    · apply Continuous.subtype_mk
      exact ((hz.comp_continuous toGQ_continuous).comp (globalPoint E)).continuous
    · apply Subtype.ext
      change globalPoint E (z (toGQ (g * g'))) = g • globalPoint E (z (toGQ g')) +
        globalPoint E (z (toGQ g))
      rw [map_mul, hc, map_add, globalPoint_act, add_comm]⟩

/-- Continuous degree-one cohomology class of a geometric cocycle. -/
def globalClass : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff m) :=
  H1pi _ _ (globalCocycle E m z hz hc ht)

/-- The local cocycle obtained from the same geometric cocycle by restriction. -/
def localCocycle : Z1 (AbsoluteGaloisGroup F) ((E⁄F).TorsionCoeff m) :=
  cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (E.torsionCoeffBaseChange τ m)
    continuous_of_discreteTopology (E.torsionCoeffBaseChange_smul τ m)
    (globalCocycle E m z hz hc ht)

theorem coe_localCocycle (g : AbsoluteGaloisGroup F) :
    (((localCocycle E τ m z hz hc ht : AbsoluteGaloisGroup F → (E⁄F).TorsionCoeff m)
      g) : (E⁄F).PointCoeff) = locPoint E τ (z (loc τ g)) := rfl

theorem torsionRes_globalClass :
    E.torsionRes τ m (globalClass E m z hz hc ht) =
      H1pi _ _ (localCocycle E τ m z hz hc ht) := by
  rw [globalClass, localCocycle, torsionRes_eq_explicitMap1, H1pi, H1pi,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, explicitMap1_mk]

end Cocycle

/-- The difference of a division point and its conjugate varies locally constantly. -/
theorem kummer_lc (T : Tate.Points E) :
    IsLocallyConstant fun g : GQ => Tate.act E g T - T :=
  (Tate.act_locallyConstant E T).comp (fun P => P - T)

theorem kummer_cocycle (T : Tate.Points E) (x y : GQ) :
    Tate.act E (x * y) T - T = (Tate.act E x T - T) + Tate.act E x (Tate.act E y T - T) := by
  rw [Tate.act_mul, map_sub]
  abel

theorem kummer_torsion (m : ℕ) (R : E.toAffine.Point) (T : Tate.Points E)
    (hT : m • T = Tate.rational E R) (g : GQ) :
    m • (Tate.act E g T - T) = 0 := by
  rw [nsmul_sub, ← map_nsmul, hT, Tate.act_rational, sub_self]

/-- The geometric difference cocycle represents the Kummer map. -/
theorem kummerMap_eq_globalClass [E.IsElliptic] (m : ℕ) (hm : 0 < m)
    (R : E.toAffine.Point) (T : Tate.Points E) (hT : m • T = Tate.rational E R) :
    E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R =
      globalClass E m (fun g => Tate.act E g T - T) (kummer_lc E T)
        (kummer_cocycle E T) (kummer_torsion E m R T hT) := by
  have he : m • globalPoint E T = E.basePointCoeff R := by
    rw [← map_nsmul, hT, globalPoint_rational]
  rw [kummerMap_eq_H1pi _ he, globalClass]
  apply congrArg (H1pi _ _)
  apply Subtype.ext
  funext g
  apply Subtype.ext
  change g • globalPoint E T - globalPoint E T =
    globalPoint E (Tate.act E (toGQ g) T - T)
  rw [map_sub, globalPoint_act]

#print axioms loc_continuous
#print axioms locPoint_injective
#print axioms locPoint_rational
#print axioms locPoint_torsion
#print axioms locPoint_act
#print axioms coe_localCocycle
#print axioms torsionRes_globalClass
#print axioms kummerMap_eq_globalClass
end
end PrimeTwists.Descent
