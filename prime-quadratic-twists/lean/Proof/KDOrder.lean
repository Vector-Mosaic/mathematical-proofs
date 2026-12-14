import KDPoly

/-!
# The local derivative and its two-primary order

The characteristic polynomial at Frobenius converts the local derivative
into the negative Frobenius of the reduced Kummer difference. Good reduction
preserves its order, and odd multiples preserve the two-part of that order.
-/

namespace PrimeTwists.Descent

open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {q : ℕ} [Fact q.Prime] (s : Fibre E q)

private theorem fibre_fixed (Y : Tate.Points E.model)
    (hy : Tate.act E.model (frob q * frob q) Y = Y) :
    s.F (s.F (s.red Y)) = s.red Y := by
  rw [s.equivariant, s.equivariant, ← Tate.act_mul, hy]

/-- For a point fixed by the square of the chosen Frobenius, its reduction
and Frobenius translate satisfy the local trace equation. -/
theorem fibre_trace_eq (Y : Tate.Points E.model)
    (hy : Tate.act E.model (frob q * frob q) Y = Y) :
    (q + 1) • s.F (s.red Y) = fibreTrace s • s.red Y := by
  have h := fibre_poly s (s.F (s.red Y))
  rw [fibre_fixed s Y hy] at h
  rw [add_smul, one_smul, add_comm]
  exact h

/-- Dividing the two coefficients by m before forming the difference
recovers the Frobenius square difference of any m-division point. -/
theorem fibre_order_identity {m k : ℕ} {b : ℤ} {Y U : Tate.Points E.model}
    (hm : q + 1 = m * k) (ha : fibreTrace s = (m : ℤ) * b)
    (hU : m • U = Y) (hy : Tate.act E.model (frob q * frob q) Y = Y) :
    k • s.F (s.red Y) - b • s.red Y =
      -s.F (s.red (Tate.act E.model (frob q * frob q) U - U)) := by
  have hn : k • s.F (s.red Y) = (q + 1) • s.F (s.red U) := by
    rw [hm, Nat.mul_comm, mul_smul, ← hU, map_nsmul, map_nsmul]
  have ht : fibreTrace s • s.F (s.F (s.red U)) = b • s.red Y := by
    rw [ha, mul_comm, mul_smul, natCast_zsmul, ← map_nsmul, ← map_nsmul,
      ← map_nsmul, hU, fibre_fixed s Y hy]
  rw [hn, ← ht, ← fibre_poly, add_smul, one_smul, map_sub, Tate.act_mul,
    ← s.equivariant, ← s.equivariant, map_sub]
  abel

private theorem odd_order_bound {A : Type*} [AddCommGroup A] {j l L C : ℕ} (T : A)
    (hT : (2 ^ j : ℕ) • T = 0) (hu : 2 ^ j ∣ C * addOrderOf T) (hl : Odd l) :
    let t := addOrderOf (L • (l • T))
    0 < t ∧ 2 ^ j ∣ C * (L * t) := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hT
  constructor
  · apply Nat.pos_of_dvd_of_pos _ (pow_pos (by decide : 0 < (2 : ℕ)) j)
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm _ L, smul_comm _ l, hT, smul_zero, smul_zero]
  · apply hu.trans
    apply Nat.mul_dvd_mul_left
    apply ((hl.coprime_two_left.pow_left j).of_dvd_left hd).dvd_of_dvd_mul_right
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm L, Nat.mul_assoc, mul_smul,
      mul_smul, addOrderOf_nsmul_eq_zero]

/-- An odd rotation increment loses no two-primary order. The multiplier L
accounts for the possible loss under transfer. -/
theorem fibre_order_bound {j k l L C : ℕ} {b : ℤ} {Y U : Tate.Points E.model}
    (hm : q + 1 = 2 ^ j * k) (ha : fibreTrace s = ((2 ^ j : ℕ) : ℤ) * b)
    (hU : (2 ^ j : ℕ) • U = Y) (hy : Tate.act E.model (frob q * frob q) Y = Y)
    (hu : 2 ^ j ∣ C * addOrderOf (Tate.act E.model (frob q * frob q) U - U))
    (hl : Odd l) :
    let t := addOrderOf (L • (l • (k • s.F (s.red Y) - b • s.red Y)))
    0 < t ∧ 2 ^ j ∣ C * (L * t) := by
  have hD : (2 ^ j : ℕ) • (Tate.act E.model (frob q * frob q) U - U) = 0 := by
    rw [nsmul_sub, ← map_nsmul, hU, hy, sub_self]
  have hF (x : s.points) : addOrderOf (s.F x) = addOrderOf x :=
    addOrderOf_injective s.F.toAddMonoidHom s.F.injective x
  have ho : addOrderOf (k • s.F (s.red Y) - b • s.red Y) =
      addOrderOf (Tate.act E.model (frob q * frob q) U - U) := by
    rw [fibre_order_identity s hm ha hU hy, addOrderOf_neg, hF, fibre_red_order s _ hD]
  apply odd_order_bound _ _ _ hl
  · rw [← addOrderOf_dvd_iff_nsmul_eq_zero, ho, addOrderOf_dvd_iff_nsmul_eq_zero]
    exact hD
  · rw [ho]
    exact hu

#print axioms fibre_trace_eq
#print axioms fibre_order_identity
#print axioms fibre_order_bound

end PrimeTwists.Descent
