import SBBase
import KDOrder
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

namespace PrimeTwists.ShaProof
open Descent WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
open scoped Classical WeierstrassCurve

/-- The squared division polynomial has leading coefficient m², a unit
in the valuation ring. Its roots are therefore integral, whereas the
abscissa of any nonzero point reducing to zero has a pole. -/
private theorem kernel_aux {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) {W : WeierstrassCurve L}
    [WeierstrassCurve.IsIntegral v.valuationSubring W]
    [(integralModel v.valuationSubring W).IsElliptic]
    [DecidableEq L] [DecidableEq (ResidueField v.valuationSubring)]
    {m : ℕ} (hm : IsUnit (m : v.valuationSubring))
    (P : W.toAffine.Point) (ht : m • P = 0) (hr : Point.reductionHom v P = 0) :
    P = 0 := by
  rcases (Point.reductionHom_eq_zero_iff v P).1 hr with h | hx
  · exact h
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  rw [Point.xCoord_some] at hx
  have hp : (W.ΨSq (m : ℤ)).eval x = 0 :=
    (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h _).mpr (zsmul_fromAffine_eq_zero_iff.mpr ht)
  let f := (integralModel v.valuationSubring W).ΨSq (m : ℤ)
  have he : aeval x f = 0 := by
    rwa [← baseChange_integralModel_eq v.valuationSubring W,
      WeierstrassCurve.baseChange, map_ΨSq, eval_map, ← aeval_def] at hp
  have hu : IsUnit f.leadingCoeff := by
    have hm' : ((m : ℤ) : v.valuationSubring) ≠ 0 := by
      rw [Int.cast_natCast]
      exact hm.ne_zero
    unfold f
    rw [leadingCoeff_ΨSq _ hm', Int.cast_natCast]
    exact hm.pow 2
  have hi : _root_.IsIntegral v.valuationSubring x := by
    refine ⟨C (↑hu.unit⁻¹ : v.valuationSubring) * f, ?_, ?_⟩
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C]
      exact hu.unit.inv_val
    · rw [← aeval_def, map_mul, he, mul_zero]
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact (hx.not_ge (ha ▸ (show v (algebraMap v.valuationSubring L a) ≤ 1 from a.2))).elim

variable {E : ShortCurve} {q : ℕ} [Fact q.Prime] (s : Fibre E q) {m : ℕ}

theorem faithful (hm : ¬ q ∣ m) (Y : Tate.Points E.model)
    (h : m • Y = 0) (hz : s.red Y = 0) : Y = 0 := by
  have hu : IsUnit (m : s.v.valuationSubring) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
      map_natCast, CharP.cast_eq_zero_iff _ q]
    exact hm
  apply kernel_aux s.v hu Y h
  let e := AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) s.eqn
  apply e.injective
  rw [map_zero]
  exact hz

theorem inertia_quiet (hm : ¬ q ∣ m) {g : GQ}
    (h : ∀ P, s.red (Tate.act E.model g P) = s.red P) : Quiet E m g := by
  intro T ht
  apply sub_eq_zero.mp
  apply faithful s hm
  · rw [nsmul_sub, ← map_nsmul, ht, map_zero, sub_self]
  · rw [map_sub, h, sub_self]

theorem red_order (hm : ¬ q ∣ m) (P : Tate.Points E.model) (hP : m • P = 0) :
    addOrderOf (s.red P) = addOrderOf P := by
  rw [addOrderOf_eq_addOrderOf_iff]
  intro n
  constructor
  · intro h
    exact faithful s hm (n • P) (by rw [smul_comm, hP, nsmul_zero]) (by rw [map_nsmul, h])
  · intro h
    rw [← map_nsmul, h, map_zero]

/-- A generator of the rotation supplies increment one. The only possible
loss in the local order comes from the transfer coefficient L. -/
theorem fibre_order_bound {k L C : ℕ} {b : ℤ} {Y U : Tate.Points E.model}
    (hqm : ¬ q ∣ m) (hm : q + 1 = m * k) (ha : fibreTrace s = (m : ℤ) * b)
    (hU : m • U = Y) (hy : Tate.act E.model (frob q * frob q) Y = Y)
    (hu : m ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) U - U)) :
    let t := addOrderOf (L • (k • s.F (s.red Y) - b • s.red Y))
    0 < t ∧ m ∣ C * (L * t) := by
  have hD : m • (Tate.act E.model (frob q * frob q) U - U) = 0 := by
    rw [nsmul_sub, ← map_nsmul, hU, hy, sub_self]
  have hF (x : s.points) : addOrderOf (s.F x) = addOrderOf x :=
    addOrderOf_injective s.F.toAddMonoidHom s.F.injective x
  have ho : addOrderOf (k • s.F (s.red Y) - b • s.red Y) =
      addOrderOf (Tate.act E.model (frob q * frob q) U - U) := by
    rw [fibre_order_identity s hm ha hU hy, addOrderOf_neg, hF, red_order s hqm _ hD]
  constructor
  · have hpos : 0 < m := Nat.pos_of_ne_zero fun h => hqm (h ▸ dvd_zero q)
    apply Nat.pos_of_dvd_of_pos _ hpos
    have ht : m • (k • s.F (s.red Y) - b • s.red Y) = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho, addOrderOf_dvd_iff_nsmul_eq_zero]
      exact hD
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm _ L, ht, nsmul_zero]
  · apply hu.trans
    apply Nat.mul_dvd_mul_left
    rw [← ho, addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm L, mul_smul,
      addOrderOf_nsmul_eq_zero]

#print axioms faithful
#print axioms inertia_quiet
#print axioms red_order
#print axioms fibre_order_bound

end PrimeTwists.ShaProof
