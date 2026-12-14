import KDLoc

/-!
# Detect local classes by evaluating at one Galois element

A coboundary vanishes at any element acting trivially on the coefficients.
For an arbitrary element, the points it fixes still bound the size of the
local invariants.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology WeierstrassCurve
open scoped Classical WeierstrassCurve

private theorem eval_eq_of_trivial_action {G M : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (g : G) (hg : ∀ P : M, g • P = P)
    (a b : Z1 G M) (i j : ℤ) (h : i • H1pi G M a = j • H1pi G M b) :
    i • (a : G → M) g = j • (b : G → M) g := by
  rw [← map_zsmul, ← map_zsmul] at h
  obtain ⟨P,hP⟩ := mem_B1_iff.mp (H1pi_eq_iff (f := i • a) (f' := j • b) |>.mp h)
  specialize hP g
  rw [hg, sub_self] at hP
  exact sub_eq_zero.mp hP.symm

attribute [-instance] DivisionRing.toRatAlgebra in
section

variable {F : Type} [Field F] [Algebra ℚ F]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
  (m : ℕ) (hm : 0 < m)

/-- A relation between the local classes forces the same relation between
their geometric cocycle values at an element fixing all m-torsion. -/
theorem local_test (R : E.toAffine.Point) (T : Tate.Points E)
    (hT : m • T = Tate.rational E R)
    (z : GQ → Tate.Points E) (hz : IsLocallyConstant z)
    (hc : ∀ x y, z (x * y) = z x + Tate.act E x (z y)) (ht : ∀ g, m • z g = 0)
    (g : AbsoluteGaloisGroup F)
    (hg : ∀ P : Tate.Points E, m • P = 0 → Tate.act E (loc τ g) P = P)
    (i j : ℤ)
    (h : i • E.torsionRes τ m (globalClass E m z hz hc ht) =
      j • E.torsionRes τ m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R)) :
    i • z (loc τ g) = j • (Tate.act E (loc τ g) T - T) := by
  have hfix : ∀ Q : (E⁄F).TorsionCoeff m, g • Q = Q := by
    intro Q
    obtain ⟨P,hP,hQ⟩ := locPoint_torsion E τ m hm Q (AddSubgroup.torsionBy.nsmul_iff.mp Q.2)
    apply Subtype.ext
    rw [coe_smul_torsionCoeff, ← hQ, ← locPoint_act, hg P hP]
  rw [kummerMap_eq_globalClass E m hm R T hT, torsionRes_globalClass, torsionRes_globalClass] at h
  have he := eval_eq_of_trivial_action g hfix _ _ i j h
  apply locPoint_injective E τ
  rw [map_zsmul, map_zsmul]
  exact congrArg Subtype.val he

include hm in
/-- Fixed points under the whole local Galois group inject into the geometric
m-torsion fixed by any specified element. -/
theorem h0_le_fixed (g : AbsoluteGaloisGroup F) :
    Nat.card (H0 (AbsoluteGaloisGroup F) ((E⁄F).TorsionCoeff m)) ≤
      Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E (loc τ g) P = P} := by
  have : NeZero m := ⟨hm.ne'⟩
  let S := {P : Tate.Points E // m • P = 0 ∧ Tate.act E (loc τ g) P = P}
  let f : S → (E⁄F).TorsionCoeff m := fun P =>
    ⟨locPoint E τ P.val, AddSubgroup.torsionBy.nsmul_iff.mpr
      (by rw [← map_nsmul, P.property.1, map_zero])⟩
  have hinj : Function.Injective f := fun _ _ h =>
    Subtype.ext (locPoint_injective E τ (congrArg Subtype.val h))
  have : Finite S := Finite.of_injective f hinj
  have hex : ∀ Q : H0 (AbsoluteGaloisGroup F) ((E⁄F).TorsionCoeff m),
      ∃ P : S, f P = Q.val := by
    intro Q
    obtain ⟨P,hP,hQ⟩ := locPoint_torsion E τ m hm Q.val
      (AddSubgroup.torsionBy.nsmul_iff.mp Q.val.property)
    refine ⟨⟨P,hP,locPoint_injective E τ ?_⟩, Subtype.ext hQ⟩
    rw [locPoint_act, hQ]
    exact congrArg Subtype.val ((FixedPoints.mem_addSubgroup _ _ _).mp Q.property g)
  choose t ht using hex
  apply Nat.card_le_card_of_injective t
  exact fun x y h => Subtype.ext ((ht x).symm.trans ((congrArg f h).trans (ht y)))

#print axioms local_test
#print axioms h0_le_fixed
end
end PrimeTwists.Descent
