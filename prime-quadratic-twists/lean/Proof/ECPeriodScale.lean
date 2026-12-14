import ECChangeCoords
import TCUniformization

/-!
# Rescaling a complex period lattice

The map z ↦ uz on the complex tori is realized by a degree-one
algebraic isogeny. Its pullback on the invariant differential is u.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open Complex TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

theorem mem_scaled (L : PeriodPair) (u : ℂˣ) (z : ℂ) :
    z ∈ (u • L).lattice ↔ ∃ w ∈ L.lattice, (u : ℂ) * w = z := by
  rw [PeriodPair.lattice_smul, Submodule.mem_map]
  rfl

theorem period_scale (L : PeriodPair) (u : ℂˣ) :
    ∃ e : Isogeny L.ellipticLatticeModel.toAffine (u • L).ellipticLatticeModel.toAffine,
      e.degree = 1 ∧
      (∀ z : ℂ, (Hom.ofIsogeny e).pointMap (L.weierstrassPoint z) =
        (u • L).weierstrassPoint ((u : ℂ) * z)) ∧
      e.pullbackDifferential (invariantDifferential (u • L).ellipticLatticeModel.toAffine) =
        (u : ℂ) • invariantDifferential L.ellipticLatticeModel.toAffine := by
  let C : VariableChange ℂ := ⟨u, 0, 0, 0⟩
  have h : C • L.ellipticLatticeModel = (u • L).ellipticLatticeModel :=
    (L.ellipticLatticeModel_smul u).symm
  refine ⟨variableChangeIsogeny C h, degree_variableChangeIsogeny C h, ?_,
    pullbackDifferential_variableChangeIsogeny_invariantDifferential C h⟩
  intro z
  have hm : (u : ℂ) * z ∈ (u • L).lattice ↔ z ∈ L.lattice :=
    PeriodPair.mul_mem_lattice_smul_iff _ _
  by_cases hz : z ∈ L.lattice
  · rw [L.weierstrassPoint_of_mem hz, Hom.pointMap_zero,
      (u • L).weierstrassPoint_of_mem (hm.mpr hz)]
  have hu := mt hm.mp hz
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
  apply (changed_iff C h _ (mt L.weierstrassPoint_eq_zero_iff.mp hz) _
    (mt (u • L).weierstrassPoint_eq_zero_iff.mp hu)).mp
  rw [Changed, L.weierstrassPoint_of_notMem hz, (u • L).weierstrassPoint_of_notMem hu]
  simp only [C, Point.xCoord_some, Point.yCoord_some, PeriodPair.weierstrassP_smul,
    PeriodPair.derivWeierstrassP_smul, zero_mul, add_zero]
  have h0 : (u : ℂ) ≠ 0 := u.ne_zero
  constructor <;> field_simp

#print axioms mem_scaled
#print axioms period_scale

end PrimeTwists.Elliptic.Specialize
