import PrimeTwists.Division

/-!
# Sah's argument at a fixed division level

A single homothety supplies a constant independent of the level and of the
rational point. Maximize the order of the translation of a division point
over the kernel of the full Tate representation. The order annihilates
all translations on that kernel, so multiplying the division point by it
makes the action of the homothety commute with every Galois element there.
-/

noncomputable section
namespace PrimeTwists.Descent

open Kummer Matrix Tate
open scoped Classical WeierstrassCurve

namespace Sah

/-- Take the largest exponent attained among the powers of two that
occur as orders. Its power of two is a common annihilator. -/
private theorem max_order {A I : Type} [AddCommGroup A] (x : I → A) (i₀ : I)
    {j : ℕ} (hx : ∀ i, (2 ^ j : ℕ) • x i = 0) :
    ∃ i : I, ∀ k : I, addOrderOf (x i) • x k = 0 := by
  let P (a : ℕ) := ∃ i, addOrderOf (x i) = 2 ^ a
  have h (i : I) : ∃ a ≤ j, addOrderOf (x i) = 2 ^ a :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hx i))
  obtain ⟨a, ha, hi⟩ := h i₀
  obtain ⟨i, he⟩ := Nat.findGreatest_spec (P := P) ha ⟨i₀, hi⟩
  refine ⟨i, fun k => addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_⟩
  obtain ⟨b, hb, hk⟩ := h k
  rw [hk, he]
  exact pow_dvd_pow 2 (Nat.le_findGreatest hb (show P b from ⟨k, hk⟩))

private theorem unit_inverse {u : ℤ_[2]} (hu : u ≠ 1) :
    ∃ c : ℤ_[2], c * (u - 1) = ((2 ^ (u - 1).valuation : ℕ) : ℤ_[2]) := by
  let ε := PadicInt.unitCoeff (sub_ne_zero.mpr hu)
  have h : u - 1 = (ε : ℤ_[2]) * (2 : ℤ_[2]) ^ (u - 1).valuation := by
    simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec (sub_ne_zero.mpr hu)
  refine ⟨↑(ε⁻¹), ?_⟩
  calc
    _ = ↑(ε⁻¹) * ((ε : ℤ_[2]) * (2 : ℤ_[2]) ^ (u - 1).valuation) := congrArg _ h
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul, Nat.cast_pow, Nat.cast_ofNat]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Remove the unit part of the scalar difference on finite torsion by
reducing its inverse unit. This includes level zero. -/
private theorem finite_scalar {σ : GQ} {u c : ℤ_[2]} {C : ℕ}
    (hσ : ρ E σ = u • (1 : Mat)) (hc : c * (u - 1) = C) (j : ℕ) :
    ∃ d : ℕ, ∀ X : Tate.Points E, (2 ^ j : ℕ) • X = 0 →
      d • (act E σ X - X) = C • X := by
  refine ⟨(PadicInt.toZModPow j c).val, fun X hX => ?_⟩
  obtain ⟨v, rfl⟩ := (tors_kernel E j X).mp hX
  obtain ⟨y, rfl⟩ := surjective_red j v
  rw [tors_equivariant, hσ, ← red_mulVec, smul_mulVec, one_mulVec,
    ← map_sub, ← map_nsmul, ← map_nsmul]
  apply congrArg (tors E j)
  rw [← map_sub, show u • y - y = (u - 1) • y by rw [sub_smul, one_smul]]
  have he : (PadicInt.toZModPow j c).val • red j ((u - 1) • y) =
      red j (c • ((u - 1) • y)) := by
    funext i
    change (PadicInt.toZModPow j c).val • PadicInt.toZModPow j ((u - 1) * y i) =
      PadicInt.toZModPow j (c * ((u - 1) * y i))
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul _ c]
  rw [he, ← mul_smul, hc, Nat.cast_smul_eq_nsmul, map_nsmul]

omit [E.IsElliptic] in
private theorem killed (j : ℕ) (R : E.toAffine.Point) (T : Tate.Points E)
    (hT : (2 ^ j : ℕ) • T = rational E R) (g : GQ) :
    (2 ^ j : ℕ) • (act E g T - T) = 0 := by
  rw [nsmul_sub, ← map_nsmul, hT, act_rational, sub_self]

private theorem maximize (j : ℕ) (R : E.toAffine.Point) (T : Tate.Points E)
    (hT : (2 ^ j : ℕ) • T = rational E R) :
    ∃ g : GQ, ρ E g = 1 ∧ ∀ x y : GQ, ρ E x = ρ E y →
      let U := addOrderOf (act E g T - T) • T
      act E x U = act E y U := by
  let z (g : (ρ E).ker) := act E g T - T
  obtain ⟨g, hg⟩ := max_order z 1 (fun k => killed E j R T hT k)
  refine ⟨g, g.property, fun x y he => ?_⟩
  let k : (ρ E).ker := ⟨x⁻¹ * y, by
    change ρ E (x⁻¹ * y) = 1
    rw [map_mul, ← he, ← map_mul, inv_mul_cancel, map_one]⟩
  have hfix : act E k (addOrderOf (z g) • T) = addOrderOf (z g) • T := by
    rw [map_nsmul, ← sub_eq_zero, ← nsmul_sub]
    exact hg k
  have heq := congrArg (act E x) hfix
  rw [← act_mul, show x * (k : GQ) = y from mul_inv_cancel_left x y] at heq
  exact heq.symm

omit [E.IsElliptic] in
/-- Sah's identity on a multiple U of the original division point.
The correcting term is torsion, and its Galois differences cancel
those of the multiple C • U. -/
private theorem descend (σ : GQ) (j C d : ℕ)
    (hs : ∀ X : Tate.Points E, (2 ^ j : ℕ) • X = 0 → d • (act E σ X - X) = C • X)
    (R : E.toAffine.Point) (U : Tate.Points E) (hU : (2 ^ j : ℕ) • U = rational E R)
    (hcomm : ∀ x, act E (σ * x) U = act E (x * σ) U) :
    ∃ Q : E.toAffine.Point, (2 ^ j : ℕ) • Q = C • R := by
  let w := act E σ U - U
  have hfix (x : GQ) : act E x (C • U - d • w) = C • U - d • w := by
    have hw : act E x w - w = act E σ (act E x U - U) - (act E x U - U) := by
      unfold w
      rw [map_sub, map_sub, ← act_mul, ← act_mul, hcomm]
      abel
    rw [map_sub, map_nsmul, map_nsmul, ← sub_eq_zero]
    calc
      _ = C • (act E x U - U) - d • (act E x w - w) := by
        rw [nsmul_sub (act E x U) U, nsmul_sub (act E x w) w]
        abel
      _ = 0 := by rw [hw, hs _ (killed E j R U hU x), sub_self]
  obtain ⟨Q, hQ⟩ := rational_of_fixed E _ hfix
  refine ⟨Q, rational_injective E ?_⟩
  rw [map_nsmul, map_nsmul, hQ, nsmul_sub, smul_comm (2 ^ j : ℕ) C,
    smul_comm (2 ^ j : ℕ) d, hU, show (2 ^ j : ℕ) • w = 0 from killed E j R U hU σ,
    nsmul_zero, sub_zero]

end Sah

/-- Up to a uniform factor, the translation order makes R divisible by
the level in the rational point group. The witness fixes the full tower
of two-power torsion points. -/
theorem sah_division_full (E : ShortCurve) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ (j : ℕ) (R : E.model.toAffine.Point) (T : Tate.Points E.model),
      (2 ^ j : ℕ) • T = rational E.model R →
      ∃ g : GQ, ρ E.model g = 1 ∧ ∃ Q : E.model.toAffine.Point,
        (2 ^ j : ℕ) • Q = C • (addOrderOf (act E.model g T - T) • R) := by
  obtain ⟨σ, u, hu, hσ⟩ := Tate.scalar E
  obtain ⟨c, hc⟩ := Sah.unit_inverse hu
  refine ⟨2 ^ (u - 1).valuation, by positivity, fun j R T hT => ?_⟩
  obtain ⟨d, hd⟩ := Sah.finite_scalar E.model hσ hc j
  obtain ⟨g, hg, hcomm⟩ := Sah.maximize E.model j R T hT
  let b := addOrderOf (act E.model g T - T)
  refine ⟨g, hg, Sah.descend E.model σ j _ d hd (b • R) (b • T) ?_ ?_⟩
  · rw [smul_comm, hT, map_nsmul]
  · intro x
    apply hcomm
    rw [map_mul, map_mul, hσ, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- One translation works for every integral coordinate of the same point. -/
theorem sah_translation_full (E : ShortCurve) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ (j : ℕ) (R : E.model.toAffine.Point) (T : Tate.Points E.model),
      (2 ^ j : ℕ) • T = rational E.model R →
      ∃ g : GQ, ρ E.model g = 1 ∧ ∀ θ : E.model.toAffine.Point →+ ℤ,
        2 ^ j ∣ C * ((θ R).natAbs * addOrderOf (act E.model g T - T)) := by
  obtain ⟨C, hC, h⟩ := sah_division_full E
  refine ⟨C, hC, fun j R T hT => ?_⟩
  obtain ⟨g, hg, Q, hQ⟩ := h j R T hT
  refine ⟨g, hg, fun θ => ?_⟩
  have he := congrArg (fun X => (θ X).natAbs) hQ
  simp only [map_nsmul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at he
  rw [Nat.mul_comm (θ R).natAbs, ← he]
  exact dvd_mul_right _ _

/-- Uniform divisibility for a Kummer translation over the level field. -/
theorem sah_translation (E : ShortCurve) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ (j : ℕ) (R : E.model.toAffine.Point) (T : Tate.Points E.model),
      (2 ^ j : ℕ) • T = rational E.model R → ∀ θ : E.model.toAffine.Point →+ ℤ,
      ∃ g : GQ, (∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 → act E.model g X = X) ∧
        2 ^ j ∣ C * ((θ R).natAbs * addOrderOf (act E.model g T - T)) := by
  obtain ⟨C, hC, h⟩ := sah_translation_full E
  refine ⟨C, hC, fun j R T hT θ => ?_⟩
  obtain ⟨g, hg, ht⟩ := h j R T hT
  refine ⟨g, fun X hX => ?_, ht θ⟩
  obtain ⟨v, rfl⟩ := (tors_kernel E.model j X).mp hX
  rw [tors_equivariant, hg, map_one, one_mulVec]

#print axioms sah_division_full
#print axioms sah_translation_full
#print axioms sah_translation

end PrimeTwists.Descent
