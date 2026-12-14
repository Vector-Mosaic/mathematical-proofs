module

public import PrimeTwists.TwistDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

@[expose] public section

/-!
# A nonzero translation from one homothety

Assume the Kummer cocycle vanishes on the kernel of the Tate action.
Sah's scalar argument makes a fixed power-of-two multiple a coboundary.
The corresponding corrected division points are then rational at all
levels. An integral coordinate on the free part of the Mordell–Weil group
prevents this for a point of infinite order.

The hypothesis on the image is the existence of a single nonidentity
scalar. The proof uses neither a lower bound on division-field degrees
nor a choice of an index for the image of the cocycle.
-/

noncomputable section

namespace PrimeTwists

open scoped Classical WeierstrassCurve
open Matrix Kummer

namespace Kummer.Action

variable {G : Type*} [Group G] (A : Action G)

/-- A cocycle vanishing on the kernel takes equal values on any two
elements inducing the same linear action. -/
theorem equal_on_fibers (hker : ∀ g, A.ρ g = 1 → A.z g = 0)
    {g h : G} (he : A.ρ g = A.ρ h) : A.z g = A.z h := by
  have hz := hker (g⁻¹ * h) (by rw [map_mul, ← he, ← map_mul, inv_mul_cancel, map_one])
  have heq := A.cocycle g (g⁻¹ * h)
  rw [mul_inv_cancel_left, hz, mulVec_zero, add_zero] at heq
  exact heq.symm

/-- Sah's identity. The scalar is central in the image of the representation
even when its preimage need not commute with any chosen lift of g. -/
theorem sah (hker : ∀ g, A.ρ g = 1 → A.z g = 0)
    {h : G} {u : ℤ_[2]} (hs : A.ρ h = u • (1 : Mat)) (g : G) :
    (u - 1) • A.z g = A.ρ g *ᵥ A.z h - A.z h := by
  have he : A.ρ (h * g) = A.ρ (g * h) := by
    rw [map_mul, map_mul, hs, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hz := A.equal_on_fibers hker he
  rw [A.cocycle, A.cocycle, hs, smul_mulVec, one_mulVec] at hz
  rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm _ (A.z h), hz, add_comm]

/-- Removing the unit part gives an integral power of two which turns
the cocycle into a coboundary. -/
theorem power_coboundary (hker : ∀ g, A.ρ g = 1 → A.z g = 0)
    {h : G} {u : ℤ_[2]} (hu : u ≠ 1) (hs : A.ρ h = u • (1 : Mat)) :
    ∃ (a : ℕ) (v : T), ∀ g, (2 ^ a : ℕ) • A.z g = A.ρ g *ᵥ v - v := by
  let a := (u - 1).valuation
  let ε := PadicInt.unitCoeff (sub_ne_zero.mpr hu)
  let b : ℤ_[2] := ↑(ε⁻¹)
  have hb : b * (u - 1) = ((2 ^ a : ℕ) : ℤ_[2]) := by
    have hfac : u - 1 = (ε : ℤ_[2]) * (2 : ℤ_[2]) ^ a := by
      simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec (sub_ne_zero.mpr hu)
    rw [hfac, ← mul_assoc, show b * (ε : ℤ_[2]) = 1 from Units.inv_mul ε, one_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨a, b • A.z h, fun g => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], ← hb, mul_smul, A.sah hker hs g, smul_sub, mulVec_smul]

end Kummer.Action

namespace Kummer.DivisionTower

variable {G C : Type*} [Group G] [AddCommGroup C] (D : DivisionTower G C)

/-- Subtract the torsion point given by the same integral Tate vector
at every level. The corrected points are fixed by the full group. -/
theorem fixed_divisions (a : ℕ) (v : T)
    (hv : ∀ g, (2 ^ a : ℕ) • D.z g = D.ρ g *ᵥ v - v) (j : ℕ) :
    ∃ Q : C, (2 ^ j : ℕ) • Q = (2 ^ a : ℕ) • D.R ∧ ∀ g, D.act g Q = Q := by
  refine ⟨(2 ^ a : ℕ) • D.point j - D.tors j (red j v), ?_, ?_⟩
  · have htor := (D.kernel j (D.tors j (red j v))).mpr ⟨_, rfl⟩
    rw [smul_sub, htor, sub_zero, smul_comm, D.division]
  · intro g
    have hf := congrArg (fun x => D.tors j (red j x)) (hv g)
    simp only [map_nsmul, map_sub, red_mulVec, ← D.equivariant, D.z_spec, smul_sub] at hf
    rw [map_sub, map_nsmul]
    rw [sub_eq_sub_iff_add_eq_add] at hf ⊢
    exact hf.trans (add_comm _ _)

end Kummer.DivisionTower

namespace Tate

/-- In a finitely generated abelian group some integral coordinate
on the free quotient detects each point of infinite order. -/
theorem integral_coordinate {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (P : M) (hP : addOrderOf P = 0) : ∃ f : M →ₗ[ℤ] ℤ, f P ≠ 0 := by
  let q := (Submodule.torsion ℤ M).mkQ
  have hq : q P ≠ 0 := by
    intro he
    change Submodule.Quotient.mk P = (0 : M ⧸ Submodule.torsion ℤ M) at he
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff] at he
    obtain ⟨a, ha⟩ := he
    change (a : ℤ) • P = 0 at ha
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hP, Nat.cast_zero, zero_dvd_iff] at ha
    exact nonZeroDivisors.ne_zero a.property ha
  let b := Module.Free.chooseBasis ℤ (M ⧸ Submodule.torsion ℤ M)
  by_contra! h
  apply hq
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact h ((b.coord i).comp q)

/-- A nontorsion point cannot have all two-power divisions in the
same finitely generated group, even after one fixed multiplication. -/
theorem not_divisible {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (P : M) (hP : addOrderOf P = 0) (a : ℕ)
    (hdiv : ∀ j : ℕ, ∃ Q, (2 ^ j : ℕ) • Q = (2 ^ a : ℕ) • P) : False := by
  obtain ⟨f, hf⟩ := integral_coordinate P hP
  let t := f ((2 ^ a : ℕ) • P)
  have ht : 0 < t.natAbs := by
    apply Int.natAbs_pos.mpr
    unfold t
    rw [map_nsmul, nsmul_eq_mul]
    exact mul_ne_zero (by positivity) hf
  obtain ⟨Q, hQ⟩ := hdiv t.natAbs
  have hd : ((2 ^ t.natAbs : ℕ) : ℤ) ∣ t := by
    refine ⟨f Q, ?_⟩
    exact (congrArg f hQ).symm.trans (by rw [map_nsmul, nsmul_eq_mul])
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  exact (Nat.lt_two_pow_self (n := t.natAbs)).not_ge (Nat.le_of_dvd ht hd')

/-- The full Galois kernel supplies a nonzero Kummer translation if the
Tate representation of a rational elliptic curve contains a nonidentity
scalar and the rational point has infinite order. -/
theorem exists_translation (E : ShortCurve) (P : E.model.toAffine.Point)
    (hP : addOrderOf P = 0)
    (hscalar : ∃ g : GQ, ∃ u : ℤ_[2], u ≠ 1 ∧ ρ E.model g = u • (1 : Kummer.Mat)) :
    ∃ g : GQ, ρ E.model g = 1 ∧ (tower E.model P).action.z g ≠ 0 := by
  by_contra! hker
  obtain ⟨h, u, hu, hs⟩ := hscalar
  let D := tower E.model P
  obtain ⟨a, v, hv⟩ := D.action.power_coboundary hker hu (h := h) hs
  apply not_divisible P hP a
  intro j
  obtain ⟨Q, hQ, hfix⟩ := D.fixed_divisions a v hv j
  obtain ⟨R, hR⟩ := rational_of_fixed E.model Q hfix
  refine ⟨R, rational_injective E.model ?_⟩
  rw [map_nsmul, map_nsmul, hR]
  exact hQ

#print axioms Kummer.Action.equal_on_fibers
#print axioms Kummer.Action.sah
#print axioms Kummer.Action.power_coboundary
#print axioms Kummer.DivisionTower.fixed_divisions
#print axioms integral_coordinate
#print axioms not_divisible
#print axioms exists_translation

end Tate

end PrimeTwists

end
