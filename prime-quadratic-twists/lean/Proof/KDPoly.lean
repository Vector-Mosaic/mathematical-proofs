import PrimeTwists.Fibre
import PrimeTwists.TateMixing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly

open WeierstrassCurve
open scoped Classical WeierstrassCurve

namespace PrimeTwists.Descent

variable {E : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre E p)

/-- The arithmetic trace of the elliptic special fibre over the prime field. -/
noncomputable abbrev fibreTrace : ℤ :=
  (p : ℤ) + 1 - Nat.card s.C.toAffine.Point

/-- The arithmetic Frobenius satisfies its characteristic polynomial on all
geometric points of the special fibre. -/
theorem fibre_poly (x : s.points) :
    s.F (s.F x) + p • x = fibreTrace s • s.F x := by
  have h := TauCeti.Isogeny.map_frobeniusAlgHom_map_frobeniusAlgHom s.C x
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_eq_card_point,
    Nat.card_zmod] at h
  unfold Fibre.F
  rw [TateReduction.frobeniusPoints_apply, TateReduction.frobeniusPoints_apply]
  exact eq_sub_iff_add_eq.mp h

/-- Good reduction at an odd prime preserves exact two-power order. -/
theorem fibre_red_order {j : ℕ} (P : Tate.Points E.model) (hP : (2^j : ℕ) • P = 0) :
    addOrderOf (s.red P) = addOrderOf P := by
  rw [addOrderOf_eq_addOrderOf_iff]
  intro n
  constructor
  · intro h
    exact s.faithful (n • P) j (by rw [smul_comm, hP, nsmul_zero]) (by rw [map_nsmul, h])
  · intro h
    rw [← map_nsmul, h, map_zero]

/-- On a full-order torsion point fixed by Frobenius squared, the characteristic
polynomial forces the trace to vanish modulo the order whenever p + 1 does. -/
theorem fibre_trace_dvd (j : ℕ)
    (hsq : ∀ P : Tate.Points E.model, (2^j : ℕ) • P = 0 → Tate.act E.model (frob p ^ 2) P = P)
    (hp : (2^j : ℕ) ∣ p + 1) : (↑(2^j : ℕ) : ℤ) ∣ fibreTrace s := by
  let P := Tate.tors E.model j (Kummer.red j (fun _ => 1))
  have ho : addOrderOf P = 2 ^ j :=
    Tate.tors_order_of_primitive E j (x := fun _ => 1) (i := 0) rfl
  have hP : (2^j : ℕ) • P = 0 := by
    rw [← ho, addOrderOf_nsmul_eq_zero]
  have hr : addOrderOf (s.red P) = 2 ^ j := (fibre_red_order s P hP).trans ho
  have hf : s.F (s.F (s.red P)) = s.red P := by
    rw [s.equivariant, s.equivariant, ← Tate.act_mul, ← sq, hsq P hP]
  have hz : (p + 1) • s.red P = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (hr.symm ▸ hp)
  rw [← hr, addOrderOf_dvd_iff_zsmul_eq_zero]
  apply s.F.injective
  rw [map_zsmul, map_zero, ← fibre_poly, hf, add_comm]
  simpa only [add_smul, one_smul] using hz

#print axioms fibre_poly
#print axioms fibre_red_order
#print axioms fibre_trace_dvd

end PrimeTwists.Descent
