import ECSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Changes of variables in affine coordinates

The coordinate formula at nonzero points agrees with evaluation of the
degree-one isogeny. Conversely a single formula holding on infinitely
many affine points determines the Weierstrass model.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing
open scoped WeierstrassCurve

variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

def Changed (C : VariableChange K) (P : W.toAffine.Point) (Q : V.toAffine.Point) : Prop :=
  P.xCoord = (C.u : K)^2 * Q.xCoord + C.r ∧
  P.yCoord = (C.u : K)^3 * Q.yCoord + C.s * ((C.u : K)^2 * Q.xCoord) + C.t

omit [IsAlgClosed K] [DecidableEq K] in
private theorem value_iff {x y : K} (h : W.toAffine.Equation x y)
    (h' : (W⁄K).toAffine.Equation x y) (f : W.toAffine.CoordinateRing) (z : K) :
    (Place.ofPrime K W.toAffine.FunctionField (pointPlace h)).valuation
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f -
        algebraMap K W.toAffine.FunctionField z) < 1 ↔ evalAlgHom h' f = z := by
  rw [IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField z,
    ← map_sub, Place.valuation_ofPrime_algebraMap_lt_one_iff, pointPlace_asIdeal,
    mem_XYIdeal_iff_evalAlgHom_eq_zero h', map_sub, AlgHom.commutes,
    Algebra.algebraMap_self_apply, sub_eq_zero]

theorem changed_iff (C : VariableChange K) (h : C • W = V)
    (P : W.toAffine.Point) (hP : P ≠ 0) (Q : V.toAffine.Point) (hQ : Q ≠ 0) :
    Changed C P Q ↔ (variableChangeIsogeny C h).toPointHom P = Q := by
  have sep : Sep (variableChangeIsogeny C h) := by
    apply (inseparableDegree_eq_one_iff_isSeparable _).mp
    have hd := (variableChangeIsogeny C h).separableDegree_mul_inseparableDegree
    rw [degree_variableChangeIsogeny, mul_eq_one] at hd
    exact hd.2
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
  subst V
  rcases P with _ | ⟨x,y,hxy⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨a,b,hab⟩
  · exact absurd rfl hQ
  have hv : (W⁄K).toAffine.Equation x y := by
    rw [show W⁄K = W from WeierstrassCurve.map_id W]
    exact hxy.1
  have hcoord : Changed C (.some x y hxy) (.some a b hab) ↔
      Point.some x y hxy = Point.equivVariableChange W C (.some a b hab) := by
    rw [Changed, Point.equivVariableChange_some, Point.some.injEq, Point.xCoord_some,
      Point.xCoord_some, Point.yCoord_some, Point.yCoord_some,
      mul_left_comm C.s, ← mul_assoc ((C.u : K)^2)]
  rw [hcoord, ← Equiv.symm_apply_eq, Point.equivVariableChange_symm_some, Point.some.injEq,
    Hom.pointMap_eq_iff, Point.equivBaseChangeSelf_some, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    coe_pointEquivDegreeOnePlace_some, some_sub_baseChange_mem_polePoints_iff,
    CoordinatePullback.xCoord_tautologicalPoint, CoordinatePullback.yCoord_tautologicalPoint,
    variableChangeIsogeny_pullback, variableChangePullback_apply, variableChangePullback_apply,
    value_iff hxy.1 hv, value_iff hxy.1 hv]
  simp only [variableChangeEquiv_symm_of_X, variableChangeEquiv_symm_root, map_mul, map_pow,
    map_add, AlgHom.commutes, Algebra.algebraMap_self_apply, evalAlgHom_of_X, evalAlgHom_root]

omit [IsAlgClosed K] [DecidableEq K] in
/-- A nonzero function in the affine coordinate ring has only finitely many
zeros. Each affine point where it vanishes gives a distinct prime factor. -/
private theorem zero_of_values {s : Set V.toAffine.Point} (hs : s.Infinite)
    (hn : ∀ Q ∈ s, Q ≠ 0) (f : V.toAffine.CoordinateRing)
    (he : ∀ Q ∈ s, ∀ h : (V⁄K).toAffine.Equation Q.xCoord Q.yCoord,
      evalAlgHom h f = 0) : f = 0 := by
  by_contra hf
  have hfin := Ideal.finite_factors (show Ideal.span {f} ≠ 0 from
    fun h => hf (Ideal.span_singleton_eq_bot.mp h))
  let S := {v : IsDedekindDomain.HeightOneSpectrum V.toAffine.CoordinateRing |
    v.asIdeal ∣ Ideal.span {f}}
  have : Finite ↥S := hfin
  have hQ (Q : s) := (Point.nonsingular_coords (hn Q.val Q.property)).1
  let j : s → S := fun Q => ⟨pointPlace (hQ Q), by
    have hv : (V⁄K).toAffine.Equation Q.val.xCoord Q.val.yCoord := by
      rw [show V⁄K = V from WeierstrassCurve.map_id V]
      exact hQ Q
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      pointPlace_asIdeal, mem_XYIdeal_iff_evalAlgHom_eq_zero hv]
    exact he _ Q.property hv⟩
  apply hs
  rw [← Set.finite_coe_iff]
  refine Finite.of_injective j ?_
  intro P Q h
  have hpq : pointPlace (hQ P) = pointPlace (hQ Q) :=
    congrArg (fun v : S => v.val) h
  obtain ⟨hx,hy⟩ := (pointPlace_eq_iff _ _).mp hpq
  exact Subtype.ext (Point.eq_of_coords (hn P.val P.property) (hn Q.val Q.property) hx hy)

omit [IsAlgClosed K] [DecidableEq K] [W.IsElliptic] in
/-- On infinitely many affine points the coordinate equations force the
change of variables to have exactly the asserted target. -/
theorem change_of_many (C : VariableChange K)
    (hs : Set.Infinite {Q : V.toAffine.Point | Q ≠ 0 ∧
      ∃ P : W.toAffine.Point, P ≠ 0 ∧ Changed C P Q}) : C • W = V := by
  rw [← equation_X_root_iff, equation_iff']
  refine zero_of_values hs (fun _ h => h.1) _ ?_
  rintro Q ⟨_, P, hP, hx, hy⟩ hQ
  simp only [baseChange_a₁, baseChange_a₂, baseChange_a₃, baseChange_a₄, baseChange_a₆,
    map_add, map_sub, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply,
    evalAlgHom_of_X, evalAlgHom_root]
  rw [mul_left_comm C.s, ← mul_assoc ((C.u : K)^2)] at hy
  rw [← equation_iff', ← variableChange_equation, ← hx, ← hy]
  exact (Point.nonsingular_coords hP).1

#print axioms changed_iff
#print axioms change_of_many

end PrimeTwists.Elliptic.Specialize
