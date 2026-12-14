import ECPeriodScale
import TCTorsion

/-!
# The analytic kernel of a lattice inclusion

For L ≤ M the image of M on the curve of L is M/L. Choosing a lift
a(i) of each kernel point i gives the decomposition w − a(i) of M
used in the sums of Weierstrass coordinates.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

def periodKernel (L M : PeriodPair) :
    AddSubgroup (L.ellipticLatticeModel⁄ℂ).toAffine.Point :=
  M.lattice.toAddSubgroup.map L.weierstrassPointHom

theorem period_mem (L M : PeriodPair) (h : L.lattice ≤ M.lattice) (z : ℂ) :
    L.weierstrassPoint z ∈ periodKernel L M ↔ z ∈ M.lattice := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hzw : z - w ∈ L.lattice := L.weierstrassPoint_eq_weierstrassPoint_iff.mp he.symm
    exact (sub_add_cancel z w) ▸ M.lattice.add_mem (h hzw) hw
  · exact fun hz => ⟨z, hz, rfl⟩

theorem period_card (L M : PeriodPair) (_h : L.lattice ≤ M.lattice) :
    Nat.card (periodKernel L M) = L.lattice.toAddSubgroup.relIndex M.lattice.toAddSubgroup := by
  rw [← L.ker_weierstrassPointHom, AddSubgroup.relIndex_ker]
  rfl

theorem period_reps (L M : PeriodPair) (h : L.lattice ≤ M.lattice) :
    ∃ (a : periodKernel L M → ℂ) (e : periodKernel L M × L.lattice ≃ M.lattice),
      (∀ i, L.weierstrassPoint (a i) = i.val) ∧
      ∀ i w, (e (i, w) : ℂ) = (w : ℂ) - a i := by
  have lifts (i : periodKernel L M) :
      ∃ z ∈ M.lattice, L.weierstrassPoint z = i.val := i.property
  choose a ha he using lifts
  let j : periodKernel L M × L.lattice → M.lattice :=
    fun x => ⟨x.2.val - a x.1, M.lattice.sub_mem (h x.2.property) (ha _)⟩
  have hj (i : periodKernel L M) (w : L.lattice) :
      L.weierstrassPoint (j (i,w)) = -L.weierstrassPoint (a i) := by
    change L.weierstrassPointHom (w.val - a i) = _
    rw [map_sub, L.weierstrassPointHom_apply, L.weierstrassPointHom_apply,
      L.weierstrassPoint_coe, zero_sub]
  refine ⟨a, Equiv.ofBijective j ⟨?_, ?_⟩, he, fun _ _ => rfl⟩
  · rintro ⟨i,w⟩ ⟨i',w'⟩ hij
    have hi : i = i' := by
      have hh := hj i w
      rw [hij, hj] at hh
      exact Subtype.ext ((he i).symm.trans ((neg_injective hh.symm).trans (he i')))
    subst i'
    have hh : (w : ℂ) - a i = (w' : ℂ) - a i := congrArg Subtype.val hij
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp hh))
  · intro z
    let i : periodKernel L M :=
      ⟨L.weierstrassPoint (-z.val), (period_mem L M h _).mpr (M.lattice.neg_mem z.property)⟩
    have hw : a i - -z.val ∈ L.lattice := L.weierstrassPoint_eq_weierstrassPoint_iff.mp (he i)
    refine ⟨(i, ⟨_, hw⟩), Subtype.ext ?_⟩
    change (a i - -z.val) - a i = z.val
    abel

#print axioms period_mem
#print axioms period_card
#print axioms period_reps

end PrimeTwists.Elliptic.Specialize
