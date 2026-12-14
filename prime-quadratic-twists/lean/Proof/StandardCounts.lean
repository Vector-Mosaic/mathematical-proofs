import GeneralTwists
import PrimeTwists.Clopen

/-!
# Literal prime counts for the twists of any Weierstrass equation

With the library convention for the quadratic algebra, the parameter
pair (0, −p) gives the twist by p, and (0, p) the twist by −p.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve

/-- One positive lower bound holds for each count at every sufficiently
large cutoff. Each prime is counted at most once per count. -/
theorem standard_counts (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h : SignedSilverman (ShortCurve.ofWeierstrass W)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point = 0 ∨
          Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point = 0)).card : ℝ) ∧
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point ∨
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point)).card : ℝ) := by
  have hz : PrimeProportion (fun p =>
      Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point = 0 ∨
      Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point = 0) := by
    apply h.1.mono
    rintro p hp ⟨_, hr⟩
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h' := general_twist_rank W _ (neg_ne_zero.mpr hn)
    rw [neg_neg] at h'
    rw [general_twist_rank W p hn, h']
    exact hr
  have hp : PrimeProportion (fun p =>
      0 < Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point ∨
      0 < Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point) := by
    apply h.2.mono
    rintro p hp ⟨_, hr⟩
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h' := general_twist_rank W _ (neg_ne_zero.mpr hn)
    rw [neg_neg] at h'
    rw [general_twist_rank W p hn, h']
    exact hr
  obtain ⟨a, ha, h₁⟩ := hz
  obtain ⟨b, hb, h₂⟩ := hp
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [h₁, h₂] with n hn hm
  have hnn : 0 ≤ (Nat.primeCounting n : ℝ) := Nat.cast_nonneg _
  unfold primeCount at hn hm
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_left a b) hnn).trans ?_
    convert hn using 4
  · refine (mul_le_mul_of_nonneg_right (min_le_right a b) hnn).trans ?_
    convert hm using 4

#print axioms standard_counts
end PrimeTwists
