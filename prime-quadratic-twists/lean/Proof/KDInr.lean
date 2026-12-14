import Mathlib
import PrimeTwists.TateReductionPlace

/-!
# Inertia at large primes

For each finite Galois layer clear a single denominator for a primitive
element and all inverses of differences between it and its conjugates.
Away from the divisors of this denominator inertia cannot move the
primitive element without identifying two distinct reductions.
-/

namespace PrimeTwists.Descent

open IsLocalRing

/-- Trivial action on the residue field of our chosen place above p. -/
def Inr (p : ℕ) [Fact p.Prime] (g : GQ) : Prop :=
  ∀ x : Tate.K, TateReduction.valuation p x ≤ 1 → TateReduction.valuation p (g x - x) < 1

section Denominators

variable (p : ℕ) [Fact p.Prime]
local notation "w" => TateReduction.valuation p

private theorem int_unit {d : ℤ} (hd : d ≠ 0) (hp : d.natAbs < p) :
    w (d : Tate.K) = 1 := by
  let R := (w).valuationSubring
  have : CharP (ResidueField R) p :=
    TateReduction.charP_of_lt_one p w (TateReduction.valuation_prime p)
  have hu : IsUnit (d : R) := by
    rw [← residue_ne_zero_iff_isUnit, map_intCast, Ne, CharP.intCast_eq_zero_iff]
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hp
  simpa only [map_intCast] using
    (Valuation.valuationSubring.integers w).isUnit_iff_valuation_eq_one.mp hu

private theorem integral_of_small_denominator {d : ℤ} (hd : d ≠ 0) (hp : d.natAbs < p)
    {z : Tate.K} (hz : IsIntegral ℤ (d • z)) : w z ≤ 1 := by
  have h : IsIntegral (w).valuationSubring (d • z) := hz.tower_top
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
  have hle : w (d • z) ≤ 1 := by rw [← ha]; exact a.property
  rwa [zsmul_eq_mul, map_mul, int_unit p hd hp, one_mul] at hle

end Denominators


/-- Inertia acts trivially on a fixed finite normal layer for all large primes. -/
theorem eventually_inr_layer (L : IntermediateField ℚ Tate.K)
    [FiniteDimensional ℚ L] [Normal ℚ L] :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], ∀ g : GQ, Inr p g → g ∈ L.fixingSubgroup := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  let S : Finset L := insert α (Finset.univ.image fun σ : Gal(L/ℚ) ↦ (σ α - α)⁻¹)
  obtain ⟨d, hd, hs⟩ := exists_integral_multiples ℤ ℚ S
  refine ⟨d.natAbs, fun p hp _ g hg ↦ ?_⟩
  let v := TateReduction.valuation p
  let i := algebraMap L Tate.K
  have hbound (z : L) (hz : z ∈ S) : v (i z) ≤ 1 := by
    apply integral_of_small_denominator p hd hp
    rw [← map_zsmul]
    exact (hs z hz).algebraMap
  have hx := hg _ (hbound α (Finset.mem_insert_self _ _))
  let σ := g.restrictNormal L
  have hσ : σ α = α := by
    by_contra hne
    have hi := hbound ((σ α - α)⁻¹)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩))
    have hsmall : v (i (σ α - α)) < 1 := by
      dsimp only [i, σ]
      rw [map_sub, AlgEquiv.restrictNormal_commutes]
      exact hx
    have hh : v (i (σ α - α)) * v (i ((σ α - α)⁻¹)) < 1 :=
      (mul_le_of_le_one_right' hi).trans_lt hsmall
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one, map_one] at hh
    exact lt_irrefl _ hh
  have hfixed : σ ∈ (⊤ : IntermediateField ℚ L).fixingSubgroup := by
    rw [← hα, IntermediateField.fixingSubgroup_adjoin_simple]
    exact hσ
  rw [← L.restrictNormalHom_ker]
  change σ = 1
  exact AlgEquiv.ext fun x ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfixed x (by simp)

/-- Every open subgroup contains inertia at every sufficiently large prime. -/
theorem eventually_inr_mem (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime], ∀ g : GQ, Inr p g → g ∈ H := by
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Tate.K _).mp (hH.mem_nhds H.one_mem)
  let L := IntermediateField.normalClosure ℚ E Tate.K
  obtain ⟨N, hN⟩ := eventually_inr_layer L
  exact ⟨N, fun p hp _ g hg ↦ hsub (IntermediateField.fixingSubgroup_le E.le_normalClosure
    (hN p hp g hg))⟩

#print axioms eventually_inr_mem

end PrimeTwists.Descent
