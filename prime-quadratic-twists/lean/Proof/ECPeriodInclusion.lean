import ECPeriodSum
import ECVeluCoords
import ECVeluScalar
import ECChangeCoords
import ECPeriodKernel

/-!
# The normalized isogeny attached to an inclusion of complex period lattices

Take the Vélu quotient by the image of the larger lattice in the smaller
torus. Its coordinates agree with the regrouped Weierstrass series on
all points outside the kernel. This identifies the target with the exact
model of the larger lattice and leaves the differential unchanged.
-/

noncomputable section

namespace PrimeTwists.Elliptic.Specialize

open Complex TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private theorem coord_agreement (L M : PeriodPair) (h : L.lattice ≤ M.lattice)
    [Finite (periodKernel L M)] (z : ℂ) (hz : z ∉ M.lattice) :
    Changed 1 ((veluIsogeny L.ellipticLatticeModel.toAffine (periodKernel L M)).toPointHom
      (L.weierstrassPoint z)) (M.weierstrassPoint z) := by
  let _ := Fintype.ofFinite (periodKernel L M)
  obtain ⟨a, e, ha, he⟩ := period_reps L M h
  obtain ⟨hx, hy⟩ := period_sum L M a e he z hz
  simp only [L.weierstrassPoint_add, ha] at hx hy
  obtain ⟨hx', hy'⟩ := velu_coords (W := L.ellipticLatticeModel) (periodKernel L M)
    (L.weierstrassPoint z) (mt (period_mem L M h z).mp hz)
  simp only [Changed, VariableChange.one_def, Units.val_one, one_pow, one_mul, add_zero, zero_mul]
  exact ⟨hx'.trans hx.symm, hy'.trans hy.symm⟩

theorem period_inclusion (L M : PeriodPair) (h : L.lattice ≤ M.lattice)
    (hn : L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup ≠ 0) :
    ∃ e : Isogeny L.ellipticLatticeModel.toAffine M.ellipticLatticeModel.toAffine,
      e.degree = L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup ∧
      (∀ z : ℂ, (Hom.ofIsogeny e).pointMap (L.weierstrassPoint z) = M.weierstrassPoint z) ∧
      e.pullbackDifferential (invariantDifferential M.ellipticLatticeModel.toAffine) =
        invariantDifferential L.ellipticLatticeModel.toAffine := by
  have hc := period_card L M h
  have : Finite (periodKernel L M) := Nat.finite_of_card_ne_zero (hc.trans_ne hn)
  let V := veluCurve L.ellipticLatticeModel.toAffine (periodKernel L M)
  let q : Isogeny L.ellipticLatticeModel.toAffine V.toAffine :=
    veluIsogeny L.ellipticLatticeModel.toAffine (periodKernel L M)
  have hker (z : ℂ) : q.toPointHom (L.weierstrassPoint z) = 0 ↔ z ∈ M.lattice := by
    rw [← mem_ker_iff_toPointHom_eq_zero, show q.ker = periodKernel L M from ker_veluIsogeny _ _]
    exact period_mem L M h z
  have hv : (1 : VariableChange ℂ) • V = M.ellipticLatticeModel := by
    apply change_of_many
    apply ((Set.finite_singleton (0 : M.ellipticLatticeModel.toAffine.Point)).infinite_compl).mono
    intro Q hQ
    obtain ⟨z, rfl⟩ := M.weierstrassPoint_surjective Q
    have hz : z ∉ M.lattice := mt M.weierstrassPoint_eq_zero_iff.mpr hQ
    exact ⟨hQ, q.toPointHom (L.weierstrassPoint z), mt (hker z).mp hz, coord_agreement L M h z hz⟩
  refine ⟨(variableChangeIsogeny 1 hv).comp q, ?_, ?_, ?_⟩
  · rw [degree_comp, degree_variableChangeIsogeny, one_mul]
    exact (degree_veluIsogeny _ _).trans hc
  · intro z
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
      Hom.pointMap_ofIsogeny_eq_toPointHom, Hom.pointMap_ofIsogeny_eq_toPointHom]
    by_cases hz : z ∈ M.lattice
    · rw [(hker z).mpr hz, map_zero, M.weierstrassPoint_of_mem hz]
    exact (changed_iff 1 hv _ (mt (hker z).mp hz) _
      (mt M.weierstrassPoint_eq_zero_iff.mp hz)).mp (coord_agreement L M h z hz)
  · rw [pullbackDifferential_comp, LinearMap.comp_apply,
      pullbackDifferential_variableChangeIsogeny_invariantDifferential,
      VariableChange.one_def, Units.val_one, one_smul]
    exact velu_pullback (W := L.ellipticLatticeModel) (by norm_num) (periodKernel L M)

#print axioms period_inclusion

end PrimeTwists.Elliptic.Specialize
