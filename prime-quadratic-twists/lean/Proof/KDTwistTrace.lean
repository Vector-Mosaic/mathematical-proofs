import KDPoly
import PrimeTwists.TwistDescent

open scoped Classical WeierstrassCurve

namespace PrimeTwists.Descent

section Polynomial

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)

/-- Reduction is faithful on the two-primary torsion, so the polynomial identity
in each good fibre holds on the corresponding geometric torsion in characteristic zero. -/
theorem fibre_poly_act (j : ℕ) (P : Tate.Points B.model) (hP : (2^j : ℕ) • P = 0) :
    Tate.act B.model (frob p) (Tate.act B.model (frob p) P) + p • P =
      fibreTrace s • Tate.act B.model (frob p) P := by
  apply sub_eq_zero.mp
  apply s.faithful _ j
  · rw [nsmul_sub, nsmul_add, ← map_nsmul, ← map_nsmul, smul_comm (2^j : ℕ) p,
      smul_comm (2^j : ℕ) (fibreTrace s), ← map_nsmul, hP]
    simp [zsmul_zero]
  · rw [map_sub, map_add, map_nsmul, map_zsmul, ← s.equivariant,
      ← s.equivariant, fibre_poly, sub_self]

/-- Full-order points at every level determine the integral coefficient uniquely. -/
theorem fibre_trace_unique (a : ℤ)
    (ha : ∀ j : ℕ, ∀ P : Tate.Points B.model, (2^j : ℕ) • P = 0 →
      Tate.act B.model (frob p) (Tate.act B.model (frob p) P) + p • P =
        a • Tate.act B.model (frob p) P) : fibreTrace s = a := by
  have hd (j : ℕ) : (2^j : ℕ) ∣ (fibreTrace s - a).natAbs := by
    let P := Tate.tors B.model j (Kummer.red j (fun _ => 1))
    have ho : addOrderOf P = 2 ^ j :=
      Tate.tors_order_of_primitive B j (x := fun _ => 1) (i := 0) rfl
    have hP : (2^j : ℕ) • P = 0 := by rw [← ho, addOrderOf_nsmul_eq_zero]
    have hz : (fibreTrace s - a) • P = 0 := by
      apply (Tate.act B.model (frob p)).injective
      rw [map_zsmul, map_zero, sub_zsmul, ← fibre_poly_act s j P hP, ha j P hP, add_neg_cancel]
    have h := Int.natAbs_dvd_natAbs.mpr (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz)
    simpa only [Int.natAbs_natCast, ho] using h
  by_contra hne
  have hpos := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd hpos (hd _))

/-- The trace depends only on the curve and the rational prime. -/
theorem fibre_trace_independent (t : Fibre B p) : fibreTrace s = fibreTrace t :=
  fibre_trace_unique s _ (fibre_poly_act t)

end Polynomial

/-- A quadratic twist multiplies the Frobenius trace by its quadratic character.
The two fibres need not use the same extension of the p-adic valuation. -/
theorem fibre_trace_twist (B : ShortCurve) {d : ℤ} (hd : (d : ℚ) ≠ 0)
    (χ : QuadraticAction d) {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    (s' : Fibre (B.twist d hd) p) :
    fibreTrace s' = (χ.χ (frob p) : ℤ) * fibreTrace s := by
  apply fibre_trace_unique s'
  intro j P hP
  apply (Tate.twistEquiv B hd χ).injective
  rw [map_add, map_nsmul, map_zsmul, Tate.twistEquiv_act, Tate.twistEquiv_act, map_zsmul]
  have h := fibre_poly_act s j (Tate.twistEquiv B hd χ P) (by rw [← map_nsmul, hP, map_zero])
  rcases Int.units_eq_one_or (χ.χ (frob p)) with he | he <;> simpa [he] using h

#print axioms fibre_poly_act
#print axioms fibre_trace_unique
#print axioms fibre_trace_independent
#print axioms fibre_trace_twist

end PrimeTwists.Descent
