module

public import PrimeTwists.OrderLatticeBasic
public import PrimeTwists.LocalWeightInput

@[expose] public section

/-!
# Torsion-plane transports from integral Tate actions

Use bases in which the alternating pairing has the standard determinant
formula. An intertwiner with nonzero determinant then transports the
reduced actions with multiplier equal to that determinant. In particular,
conjugation by a unit transports the pairing with multiplier one.
-/

noncomputable section
namespace PrimeTwists
open Orientations LatticeTheta Matrix

/-- The integral Tate action in a fixed symplectic basis. -/
structure OrderTate (A : OrderLattice) (r : ℕ) [Fact r.Prime] where
  rep : A.R →+* Matrix (Fin 2) (Fin 2) ℤ_[r]
  trace : ∀ a, (rep a).trace = (A.tr a : ℤ_[r])
  det : ∀ a, (rep a).det = (A.deg a : ℤ_[r])
  deg_unit : ∀ u : A.Rˣ, A.deg u = 1

namespace OrderTate

variable {A A' : OrderLattice} {r : ℕ} [Fact r.Prime]

/-- Reduction of the whole order action, preserving composition. -/
def red (T : OrderTate A r) : A.R →+* Matrix (Fin 2) (Fin 2) (ZMod r) :=
  PadicInt.toZMod.mapMatrix.comp T.rep

theorem red_det (T : OrderTate A r) (a : A.R) :
    (T.red a).det = (A.deg a : ZMod r) := by
  change (PadicInt.toZMod.mapMatrix (T.rep a)).det = _
  rw [← RingHom.map_det, T.det, map_intCast]

/-- The alternating form in the chosen basis. -/
def form (r : ℕ) : LinearMap.BilinForm (ZMod r) (Plane r) :=
  LinearMap.mk₂ (ZMod r) (fun v w : Plane r => v 0 * w 1 - v 1 * w 0)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Pi.add_apply]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem form_apply (r : ℕ) (v w : Plane r) :
    form r v w = v 0 * w 1 - v 1 * w 0 := rfl

theorem form_alt (r : ℕ) : (form r).IsAlt := by
  intro v
  rw [form_apply, mul_comm, sub_self]

theorem form_nd (r : ℕ) : (form r).Nondegenerate := by
  constructor
  · intro v hv
    funext i
    fin_cases i
    · simpa [form_apply] using hv ![0, 1]
    · simpa [form_apply] using hv ![1, 0]
  · intro v hv
    funext i
    fin_cases i
    · simpa [form_apply] using hv ![0, 1]
    · simpa [form_apply] using hv ![1, 0]

theorem form_mul (r : ℕ) (f : Matrix (Fin 2) (Fin 2) (ZMod r)) (v w : Plane r) :
    form r (f *ᵥ v) (f *ᵥ w) = f.det * form r v w := by
  simp only [form_apply, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

scoped instance prime {n : ℕ} (j : ↥n.primeFactors) : Fact j.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors j.property⟩

abbrev Charts (A : OrderLattice) (δ : ℤ) :=
  ∀ j : ↥δ.natAbs.primeFactors, OrderTate A j.val

variable {H : Type} [CommGroup H]

/-- Restrict the integral actions to the trace-zero lattice. -/
abbrev signInput (A : OrderLattice) (δ : ℤ) (D : Prescription GQ H) (T : Charts A δ) :
    SignInput D δ A.N where
  J := ↥δ.natAbs.primeFactors
  r j := j.val
  index := Equiv.refl _
  hr _ := rfl
  B j := form j.val
  alt j := form_alt j.val
  nd j := form_nd j.val
  X j := (T j).rep.toAddMonoidHom.comp A.ι
  tr j x := by
    change ((T j).rep (A.ι x)).trace = _
    rw [(T j).trace, A.trace_zero, Int.cast_zero]
  det j x := by
    change ((T j).rep (A.ι x)).det = _
    rw [(T j).det, A.degree, Int.cast_natCast]

variable {δ : ℤ} (D : Prescription GQ H) (hs : Squarefree δ.natAbs) (hd : δ.natAbs ∣ D.M)

/-- A reduced intertwiner of the indicated determinant supplies all the
torsion-plane data needed for comparison of the two local signs. -/
def transport (T : Charts A δ) (T' : Charts A' δ)
    (x : A.N) (hx : useful D δ.natAbs x) (y : A'.N) (hy : useful D δ.natAbs y)
    (j : ↥δ.natAbs.primeFactors) (h : ℤ) (f : Matrix (Fin 2) (Fin 2) (ZMod j.val))
    (hint : (T' j).red (A'.ι y) * f = f * (T j).red (A.ι x))
    (hdet : f.det = (h : ZMod j.val)) (hne : f.det ≠ 0) :
    Transport (((signInput A δ D T).data hs hd).torsion x hx j)
      (((signInput A' δ D T').data hs hd).torsion y hy j) h where
  f := f.toLinearEquiv' (f.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hne)).nonempty_invertible.some
  intertwines v := by
    change (T' j).red (A'.ι y) *ᵥ (f *ᵥ v) = f *ᵥ ((T j).red (A.ι x) *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, hint]
  similitude v w := by
    change form j.val (f *ᵥ v) (f *ᵥ w) = (h : ZMod j.val) * form j.val v w
    rw [form_mul, hdet]

/-- Conjugation by an order unit preserves every local sign. -/
def unit_transport (T : Charts A δ)
    (x : A.N) (hx : useful D δ.natAbs x) (y : A.N) (hy : useful D δ.natAbs y)
    (j : ↥δ.natAbs.primeFactors) (g : A.Rˣ)
    (he : A.ι y = (g : A.R) * A.ι x * ↑g⁻¹) :
    Transport (((signInput A δ D T).data hs hd).torsion x hx j)
      (((signInput A δ D T).data hs hd).torsion y hy j) 1 := by
  have hdet : ((T j).red g).det = 1 := by rw [red_det, (T j).deg_unit, Int.cast_one]
  refine transport D hs hd T T x hx y hy j 1 ((T j).red g) ?_
    (by rw [hdet, Int.cast_one]) (by rw [hdet]; exact one_ne_zero)
  rw [← map_mul, ← map_mul, he, mul_assoc, Units.inv_mul, mul_one]

end OrderTate

#print axioms OrderTate.signInput
#print axioms OrderTate.transport
#print axioms OrderTate.unit_transport
end PrimeTwists
