import HAnalytic

/-!
# Degree of a scalar map with cyclic kernel

The uniformization identifies the kernel with the classes of z satisfying
a z ∈ M. When each such z is an integral multiple of t modulo L, the degree
is exactly the order of the point represented by t.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic.Specialize Complex TauCeti Isogeny
open scoped Classical WeierstrassCurve

theorem cyclic_period_hom (L M : PeriodPair) (u : ℂˣ) (t : ℂ)
    (hu : ∀ z ∈ L.lattice, (u : ℂ) * z ∈ M.lattice)
    (ht : (u : ℂ) * t ∈ M.lattice)
    (hk : ∀ z : ℂ, (u : ℂ) * z ∈ M.lattice → ∃ k : ℤ, z - k*t ∈ L.lattice) :
    ∃ e : Isogeny L.ellipticLatticeModel.toAffine M.ellipticLatticeModel.toAffine,
      e.degree = addOrderOf (L.weierstrassPoint t) ∧ e.toPointHom (L.weierstrassPoint t) = 0 ∧
      ∀ z, e.toPointHom (L.weierstrassPoint z) = M.weierstrassPoint ((u : ℂ) * z) := by
  obtain ⟨e, _, he, _⟩ := period_hom L M u hu
  simp only [Hom.pointMap_ofIsogeny_eq_toPointHom] at he
  have hz : e.toPointHom (L.weierstrassPoint t) = 0 :=
    (he t).trans (M.weierstrassPoint_of_mem ht)
  refine ⟨e, ?_, hz, he⟩
  have hker : e.toPointHom.ker = AddSubgroup.zmultiples (L.weierstrassPoint t) := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr hz)
    intro X hX
    obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective X
    obtain ⟨k, h⟩ := hk z (M.weierstrassPoint_eq_zero_iff.mp ((he z).symm.trans hX))
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨k, ?_⟩
    have hm : k • L.weierstrassPoint t = L.weierstrassPoint ((k : ℂ)*t) := by
      simpa only [PeriodPair.weierstrassPointHom_apply, zsmul_eq_mul] using
        (map_zsmul L.weierstrassPointHom k t).symm
    exact hm.trans (L.weierstrassPoint_eq_weierstrassPoint_iff.mpr h).symm
  rw [← e.card_ker_toPointHom_eq_degree, hker, Nat.card_zmultiples]

#print axioms cyclic_period_hom

end PrimeTwists.Hecke
