import SBBase
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic

/-!
# Geometric representatives of Selmer classes

Transport a continuous torsion cocycle from the separable closure to
the algebraic closure. A multiple which is a coboundary with values
in the full point group kills the image of the class in that group.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent TauCeti TauCeti.ContCohomology WeierstrassCurve
open scoped Classical WeierstrassCurve

attribute [-instance] DivisionRing.toRatAlgebra in
section

/-- The geometric representatives cover all continuous torsion classes. -/
private theorem geometric_representative (W : WeierstrassCurve ℚ) (m : ℕ)
    (c : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff m)) :
    ∃ (z : GQ → Tate.Points W) (hz : IsLocallyConstant z)
      (hc : ∀ g h, z (g * h) = z g + Tate.act W g (z h)) (ht : ∀ g, m • z g = 0),
      globalClass W m z hz hc ht = c := by
  induction c using QuotientAddGroup.induction_on with
  | _ b =>
    let σ := absoluteGaloisGroupRestrictEquiv ℚ
    let z := fun g : GQ => (globalPoint W).symm (b.val (σ g)).val
    have hσ : Function.Surjective toGQ := σ.symm.surjective
    have he (g : AbsoluteGaloisGroup ℚ) : globalPoint W (z (toGQ g)) = (b.val g).val := by
      change globalPoint W ((globalPoint W).symm (b.val (σ (σ.symm g))).val) = _
      rw [σ.apply_symm_apply, AddEquiv.apply_symm_apply]
    obtain ⟨hb,hbc⟩ := mem_Z1_iff.mp b.property
    have hz : IsLocallyConstant z :=
      ((IsLocallyConstant.iff_continuous _).mpr hb |>.comp_continuous σ.continuous).comp
        (fun P => (globalPoint W).symm P.val)
    have hc (g h : GQ) : z (g * h) = z g + Tate.act W g (z h) := by
      obtain ⟨x,rfl⟩ := hσ g
      obtain ⟨y,rfl⟩ := hσ h
      apply (globalPoint W).injective
      rw [← map_mul, he, map_add, globalPoint_act, he, he, hbc x y,
        AddSubgroup.coe_add, coe_smul_torsionCoeff, add_comm]
    have ht (g : GQ) : m • z g = 0 := by
      obtain ⟨x,rfl⟩ := hσ g
      apply (globalPoint W).injective
      rw [map_nsmul, he, AddSubgroup.torsionBy.nsmul_iff.mp (b.val x).property, map_zero]
    refine ⟨z,hz,hc,ht,?_⟩
    have h : globalCocycle W m z hz hc ht = b :=
      Subtype.ext (funext fun g => Subtype.ext (he g))
    rw [globalClass, h]
    rfl

/-- The point witnessing a coboundary can be arbitrary in the full point group. -/
private theorem kill_point_class (W : WeierstrassCurve ℚ) (m : ℕ)
    (z : GQ → Tate.Points W) (hz : IsLocallyConstant z)
    (hc : ∀ g h, z (g * h) = z g + Tate.act W g (z h)) (ht : ∀ g, m • z g = 0)
    (d : ℕ) (X : Tate.Points W) (hX : ∀ g, d • z g = Tate.act W g X - X) :
    d • explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology
      (globalClass W m z hz hc ht) = 0 := by
  rw [globalClass, H1pi, QuotientAddGroup.mk'_apply, explicitCoeff1_mk,
    ← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨globalPoint W X, fun g => ?_⟩
  change g • globalPoint W X - globalPoint W X = d • globalPoint W (z (toGQ g))
  rw [← map_nsmul, hX, map_sub, globalPoint_act]

/-- A Selmer class with image of order m supplies a locally constant geometric
cocycle with the same local Kummer conditions and full order in point cohomology. -/
theorem selmer_probe (E : ShortCurve) (m : ℕ) (hm : 0 < m)
    (c : E.model.selmerGroup placesQ m)
    (hc : addOrderOf (E.model.selmerShaMap placesQ m c).val.val = m) :
    ∃ z : GQ → Tate.Points E.model, Sel E m z ∧ FullOrder E m z := by
  obtain ⟨z,hz,hcoc,ht,he⟩ := geometric_representative E.model m c.val
  refine ⟨z, ⟨hm,hz,hcoc,ht,?_⟩, ?_⟩
  · intro v
    rw [he]
    exact (E.model.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap placesQ
      (Nat.cast_ne_zero.mpr hm.ne').isUnit).mp c.property v
  · intro d X hX
    rw [← hc, addOrderOf_dvd_iff_nsmul_eq_zero, coe_selmerShaMap, ← he]
    exact kill_point_class E.model m z hz hcoc ht d X hX

#print axioms selmer_probe

end
end PrimeTwists.ShaProof
