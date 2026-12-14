import SFibre
import SPT
import SPMTate

/-!
# Frobenius congruences at a test prime

The action of the chosen Frobenius on the torsion is conjugate to complex
conjugation. Its determinant fixes the prime modulo the torsion order,
and the characteristic polynomial on the special fibre then gives the
trace congruence.
-/

namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {q : ℕ} {χ : GQ →* ℤˣ}

theorem Inert.square {m : ℕ} (h : Inert E χ m q) :
    Quiet E m (frob q * frob q) := by
  obtain ⟨u, he⟩ := h.2.1
  intro X hX
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hs : u * cc * u⁻¹ * (u * cc * u⁻¹) = 1 := by
    rw [mul_assoc (u * cc), mul_assoc u cc u⁻¹, inv_mul_cancel_left, ← mul_assoc,
      mul_assoc u cc, hc, mul_one, mul_inv_cancel]
  rw [Tate.act_mul, he _ (by rw [← map_nsmul, hX, map_zero]), he _ hX, ← Tate.act_mul, hs]
  exact WeierstrassCurve.Affine.Point.map_id X

variable [Fact q.Prime] {ℓ j : ℕ} [Fact ℓ.Prime]

theorem Inert.dvd_succ (h : Inert E χ (ℓ^j) q) (hqm : ¬ q ∣ ℓ^j) :
    ℓ ^ j ∣ q + 1 := by
  by_cases hj : j = 0
  · simp [hj]
  have hne : q ≠ ℓ := fun e => hqm (e.symm ▸ dvd_pow_self ℓ hj)
  obtain ⟨u, he⟩ := h.2.1
  have hr : redMat ℓ j (ρ E ℓ (frob q)) = redMat ℓ j (ρ E ℓ (u * cc * u⁻¹)) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    apply tors_faithful E ℓ j
    rw [← tors_equivariant, ← tors_equivariant]
    exact he _ ((tors_kernel E ℓ j _).mpr ⟨_, rfl⟩)
  have hd := congrArg Matrix.det hr
  rw [det_level_frob E ℓ j q Fact.out hne, map_mul, map_mul, map_mul, map_mul,
    Matrix.det_mul, Matrix.det_mul, mul_comm (redMat ℓ j (ρ E ℓ u)).det, mul_assoc,
    ← Matrix.det_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
    Matrix.det_one, mul_one, det_level_cc] at hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, hd, neg_add_cancel]

/-- An exact-order point detects the trace modulo the entire prime power
even if the coefficient prime is two. -/
theorem fibre_trace_dvd (s : Fibre E q) (hqm : ¬ q ∣ ℓ^j)
    (hsq : Quiet E (ℓ^j) (frob q * frob q)) (hp : ℓ^j ∣ q + 1) :
    ((ℓ^j : ℕ) : ℤ) ∣ fibreTrace s := by
  let P := tors E ℓ j (red ℓ j (fun _ => 1))
  have ho : addOrderOf P = ℓ ^ j :=
    tors_order_of_primitive E ℓ j (x := fun _ => 1) (i := 0) rfl
  have hP : (ℓ^j : ℕ) • P = 0 := by
    rw [← ho, addOrderOf_nsmul_eq_zero]
  have hr : addOrderOf (s.red P) = ℓ ^ j := (red_order s hqm P hP).trans ho
  have hf : s.F (s.F (s.red P)) = s.red P := by
    rw [s.equivariant, s.equivariant, ← Tate.act_mul, hsq P hP]
  have hz : (q + 1) • s.red P = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (hr.symm ▸ hp)
  rw [← hr, addOrderOf_dvd_iff_zsmul_eq_zero]
  apply s.F.injective
  rw [map_zsmul, map_zero, ← fibre_poly, hf, add_comm]
  simpa only [add_smul, one_smul] using hz

theorem Inert.congruences (h : Inert E χ (ℓ^j) q) (s : Fibre E q)
    (hqm : ¬ q ∣ ℓ^j) :
    ∃ (k : ℕ) (b : ℤ), q + 1 = ℓ^j * k ∧ fibreTrace s = ((ℓ^j : ℕ) : ℤ) * b := by
  have hn := h.dvd_succ hqm
  obtain ⟨b,hb⟩ := fibre_trace_dvd s hqm h.square hn
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,b,hk,hb⟩

#print axioms Inert.square
#print axioms Inert.dvd_succ
#print axioms fibre_trace_dvd
#print axioms Inert.congruences

end PrimeTwists.ShaProof
