module

public import PrimeTwists.Tate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

@[expose] public section

/-!
# Specialization of the two-adic Kummer tower

The valuation on the algebraic closure need not be discrete. At a pole
the ordinate dominates the abscissa, which excludes points of order two
from the kernel when two is a unit. Equal torsion orders give surjectivity.
-/

noncomputable section

namespace PrimeTwists.TateReduction

open scoped Classical WeierstrassCurve
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Kummer Tate

section Valuations

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀)

/-- Lift a monic polynomial, find a root upstairs and reduce it. A root
of the lift is integral, so it lies in the valuation ring. -/
theorem residue_closed [IsAlgClosed L] : IsAlgClosed (ResidueField v.valuationSubring) := by
  apply IsAlgClosed.of_exists_root
  intro f hm hi
  have hl : f ∈ Polynomial.lifts (residue v.valuationSubring) :=
    (Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ residue_surjective f)
  obtain ⟨g, hg, hd, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L g
    (by rw [hd]; exact ne_of_gt (Polynomial.degree_pos_of_irreducible hi))
  have hint : _root_.IsIntegral v.valuationSubring x := ⟨g, hgm, hx⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have ha : g.eval a = 0 := by
    apply IsFractionRing.injective v.valuationSubring L
    rw [← Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap, hx, map_zero]
  refine ⟨residue _ a, ?_⟩
  rw [← hg, Polynomial.eval_map_apply, ha, map_zero]

theorem two_unit (h : (2 : ResidueField v.valuationSubring) ≠ 0) : v 2 = 1 := by
  have hu : IsUnit (2 : v.valuationSubring) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h
  simpa only [map_ofNat] using (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one.mp hu

variable {W : WeierstrassCurve.Affine L}
  [WeierstrassCurve.IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq L] [DecidableEq (ResidueField v.valuationSubring)]

/-- At a pole, the equation `2y + a₁x + a₃ = 0` would force
`v y ≤ v x`, contradicting the Weierstrass equation. -/
theorem reduction_kernel_two (h2 : v 2 = 1) {P : W.Point}
    (hP : (2 : ℕ) • P = 0) (hr : Point.reductionHom v P = 0) : P = 0 := by
  rcases (Point.reductionHom_eq_zero_iff v P).1 hr with h | hx
  · exact h
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  rw [Point.xCoord_some] at hx
  rw [two_nsmul, Point.some_add_self_eq_zero_iff h, evalEval_polynomialY, add_assoc] at hP
  exfalso
  apply (valuation_x_lt_valuation_y v h.left hx).not_ge
  calc
    v y = v (2 * y) := by rw [map_mul, h2, one_mul]
    _ = v (W.a₁ * x + W.a₃) := by rw [eq_neg_of_add_eq_zero_left hP, v.map_neg]
    _ ≤ v x := v.map_add_le (by
      rw [map_mul]
      exact mul_le_of_le_one_left' (valuation_a₁_le_one v))
      ((valuation_a₃_le_one v).trans hx.le)

/-- No nonzero point of two-power order is in the kernel, without a
discreteness hypothesis on the valuation. -/
theorem reduction_kernel_two_pow (h2 : v 2 = 1) (j : ℕ) (P : W.Point)
    (hP : (2 ^ j : ℕ) • P = 0) (hr : Point.reductionHom v P = 0) : P = 0 := by
  induction j generalizing P with
  | zero => simpa only [pow_zero, one_smul] using hP
  | succ j ih =>
    rw [pow_succ, mul_smul] at hP
    exact reduction_kernel_two v h2
      (ih _ hP (by rw [map_nsmul, hr, nsmul_zero])) hr

end Valuations

section Counting

/-- A homomorphism between geometric point groups of elliptic curves
over separably closed fields that is injective on two-power torsion is
also surjective there, by the exact order of each torsion group. -/
theorem torsion_surjective {L L' : Type*} [Field L] [Field L'] [IsSepClosed L]
    [IsSepClosed L'] {W : WeierstrassCurve L} [W.IsElliptic]
    {W' : WeierstrassCurve L'} [W'.IsElliptic]
    (h2 : (2 : L) ≠ 0) (h2' : (2 : L') ≠ 0)
    (r : W.toAffine.Point →+ W'.toAffine.Point) (j : ℕ)
    (hi : ∀ x : W.toAffine.Point, (2 ^ j : ℕ) • x = 0 → r x = 0 → x = 0)
    (y : W'.toAffine.Point) (hy : (2 ^ j : ℕ) • y = 0) :
    ∃ x : W.toAffine.Point, (2 ^ j : ℕ) • x = 0 ∧ r x = y := by
  let f : TauCeti.TateModuleLevel 2 W.toAffine.Point j →
      TauCeti.TateModuleLevel 2 W'.toAffine.Point j :=
    fun x => ⟨r x, AddSubgroup.torsionBy.nsmul_iff.2 (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 x.2, map_zero])⟩
  have hf : Function.Injective f := by
    intro x z he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hi
    · rw [nsmul_sub, AddSubgroup.torsionBy.nsmul_iff.1 x.2,
        AddSubgroup.torsionBy.nsmul_iff.1 z.2, sub_self]
    · rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val he
  have hc := W.natCard_tateModuleLevel (ℓ := 2) (by norm_num; exact h2) j
  have hc' := W'.natCard_tateModuleLevel (ℓ := 2) (by norm_num; exact h2') j
  have : Finite (TauCeti.TateModuleLevel 2 W'.toAffine.Point j) :=
    Nat.finite_of_card_ne_zero (by rw [hc']; positivity)
  obtain ⟨x, hx⟩ := ((Nat.bijective_iff_injective_and_card f).2
    ⟨hf, hc.trans hc'.symm⟩).2 ⟨y, AddSubgroup.torsionBy.nsmul_iff.2 hy⟩
  exact ⟨x, AddSubgroup.torsionBy.nsmul_iff.1 x.2, congrArg Subtype.val hx⟩

end Counting

section Geometric

variable {F k : Type*} [Field F] [Field k] [Fintype F] [Algebra F k] [IsAlgClosed k]

/-- The arithmetic Frobenius is bijective on an algebraically closed
field containing the finite ground field. -/
def frobeniusEquiv (F k : Type*) [Field F] [Field k] [Fintype F] [Algebra F k]
    [IsAlgClosed k] : k ≃ₐ[F] k :=
  AlgEquiv.ofBijective (FiniteField.frobeniusAlgHom F k)
    ⟨(FiniteField.frobeniusAlgHom F k).injective,
      fun x => IsAlgClosed.exists_pow_nat_eq x Fintype.card_pos⟩

variable (C : WeierstrassCurve F)

def frobeniusPoints : (C⁄k).toAffine.Point ≃+ (C⁄k).toAffine.Point :=
  Point.mapEquiv C (frobeniusEquiv F k)

theorem frobeniusPoints_apply (x : (C⁄k).toAffine.Point) :
    frobeniusPoints C x = Point.map (FiniteField.frobeniusAlgHom F k) x :=
  Point.mapEquiv_apply C (frobeniusEquiv F k) x

/-- Rational points in the special fibre are fixed pointwise. -/
theorem frobeniusPoints_fixed [DecidableEq F] (x : C.toAffine.Point) :
    frobeniusPoints C (Point.baseChange (W' := C) F k x) =
      Point.baseChange (W' := C) F k x := by
  rw [frobeniusPoints_apply]
  exact Point.map_baseChange (W' := C) (FiniteField.frobeniusAlgHom F k) x

end Geometric

#print axioms residue_closed
#print axioms two_unit
#print axioms reduction_kernel_two
#print axioms reduction_kernel_two_pow
#print axioms torsion_surjective
#print axioms frobeniusPoints
#print axioms frobeniusPoints_fixed

end PrimeTwists.TateReduction
