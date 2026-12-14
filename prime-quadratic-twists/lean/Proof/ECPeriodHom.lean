import ECPeriodInclusion
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# The isogeny of complex tori induced by a scalar

For uL ⊆ M, first rescale by u and then apply the normalized isogeny
of the lattice inclusion. The degree is the index of uL in M, and the
pullback of the invariant differential records u itself.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open Complex TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

/-- Both period lattices have full real span and nonzero covolume.
Their covolume ratio gives their relative index. -/
theorem period_index_ne_zero (L M : PeriodPair) (h : L.lattice ≤ M.lattice) :
    L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup ≠ 0 := by
  have hc := ZLattice.covolume_div_covolume_eq_relIndex' L.lattice M.lattice h
  exact fun hz => (div_ne_zero (ZLattice.covolume_ne_zero L.lattice)
    (ZLattice.covolume_ne_zero M.lattice)) (by rw [hc, hz, Nat.cast_zero])

theorem period_hom (L M : PeriodPair) (u : ℂˣ)
    (hu : ∀ w ∈ L.lattice, (u : ℂ) * w ∈ M.lattice) :
    ∃ e : Isogeny L.ellipticLatticeModel.toAffine M.ellipticLatticeModel.toAffine,
      e.degree = (u • L).lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup ∧
      (∀ z : ℂ, (Hom.ofIsogeny e).pointMap (L.weierstrassPoint z) =
        M.weierstrassPoint ((u : ℂ) * z)) ∧
      e.pullbackDifferential (invariantDifferential M.ellipticLatticeModel.toAffine) =
        (u : ℂ) • invariantDifferential L.ellipticLatticeModel.toAffine := by
  have h : (u • L).lattice ≤ M.lattice := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (mem_scaled L u z).mp hz
    exact hu w hw
  obtain ⟨f, hf, hp, hd⟩ := period_scale L u
  obtain ⟨g, hg, hq, he⟩ := period_inclusion (u • L) M h (period_index_ne_zero _ _ h)
  refine ⟨g.comp f, ?_, ?_, ?_⟩
  · rw [degree_comp, hg, hf, mul_one]
  · intro z
    rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hp, hq]
  · rw [pullbackDifferential_comp, LinearMap.comp_apply, he, hd]

#print axioms period_hom

end PrimeTwists.Elliptic.Specialize
