import RealCountOrbitWeight
import Mask

/-! # Exact archimedean test on the normalized integral grid -/
noncomputable section
namespace TwoMarked.RealCount
open Orbit Glue Comparison.Tensor QuarticGap

variable {R : ℝ} {N : ℕ} {B : Mat ℤ} {x : Label}

theorem real_integral (B : Mat ℤ) : Mask.real (rationalize B) = realMat B := by
  ext i j
  simp [rationalize,Mask.real,realMat]

theorem normalized_label (R : ℝ) (hl : label (rationalize B) = Projection.scaled 4 x) :
    readLabel (normalize R B) =
      ![x.1/R^2, x.2.1/R^6, x.2.2.1/R^4, x.2.2.2/R^4] := by
  rw [readLabel,normalize,Mask.label_scale,← real_integral,Mask.real,map_label,hl]
  simp only [Jacobian.labels, Projection.scaled,dilate,map_mul,map_ofNat,map_pow,map_intCast]
  funext i
  fin_cases i <;> simp [inv_pow,div_eq_mul_inv] <;> ring

lemma scaled_inequality (hR : 0 < R) (hN : R^24 = (N:ℝ)) {d k : ℕ}
    (he : d*k = 24) (hk : k ≠ 0) (a : ℤ) :
    |(a:ℝ) / R^d| ≤ 1 ↔ a.natAbs^k ≤ N := by
  have hp : 0 < R^d := pow_pos hR d
  rw [abs_div,abs_of_pos hp,div_le_one hp,←pow_le_pow_iff_left₀ (abs_nonneg _) hp.le hk,
    ←pow_mul,he,hN,←Int.cast_abs,←Int.natCast_natAbs]
  simp only [Int.cast_natCast,←Nat.cast_pow,Nat.cast_le]

theorem normalized_height (hR : 0 < R) (hN : R^24 = (N:ℝ))
    (hl : label (rationalize B) = Projection.scaled 4 x) :
    readLabel (normalize R B) ∈ unitLabels ↔ height x ≤ N := by
  have ht : (x.2.2.1:ℝ)/R^4 + x.2.2.2/R^4 = -(third x:ℝ)/R^4 := by
    simp [third,←add_div,add_comm]
  rw [normalized_label R hl]
  change |(x.1:ℝ)/R^2| ≤ 1 ∧ |(x.2.1:ℝ)/R^6| ≤ 1 ∧
    |(x.2.2.1:ℝ)/R^4| ≤ 1 ∧ |(x.2.2.2:ℝ)/R^4| ≤ 1 ∧
    |(x.2.2.1:ℝ)/R^4 + x.2.2.2/R^4| ≤ 1 ↔ _
  rw [ht,neg_div,abs_neg]
  simp only [height,max_le_iff,scaled_inequality hR hN (by decide : 2*12=24) (by decide),
    scaled_inequality hR hN (by decide : 6*4=24) (by decide),
    scaled_inequality hR hN (by decide : 4*6=24) (by decide)]

theorem normalized_regular (hR : 0 < R) (hl : label (rationalize B) = Projection.scaled 4 x) :
    disc (firstQuartic (normalize R B)) ≠ 0 ↔ (model x).Δ ≠ 0 := by
  have he : disc (firstQuartic (realMat B)) = (Glue.D B : ℝ) := by
    change disc (quarticOf ((Int.castRingHom ℝ).mapMatrix B) 0) =
      Int.castRingHom ℝ (disc (quarticOf B 0))
    rw [map_disc,map_quarticOf]
  rw [normalize,LocalLift.disc_scaled,he,Mask.int_disc hl]
  simp [hR.ne']

theorem normalized_soluble (hR : 0 < R) (B : Mat ℤ) :
    LocalLift.Soluble (normalize R B) ↔ LocalLift.Soluble (Mask.real (rationalize B)) := by
  rw [normalize,real_integral,Mask.soluble_scale (inv_ne_zero hR.ne')]

theorem unitTensors_iff (hR : 0 < R) (hN : R^24 = (N:ℝ))
    (hl : label (rationalize B) = Projection.scaled 4 x) :
    normalize R B ∈ unitTensors ↔ x ∈ below Set.univ N ∧
      LocalLift.Soluble (Mask.real (rationalize B)) := by
  simp only [unitTensors,Set.mem_ofPred_eq,normalized_height hR hN hl, normalized_regular hR hl,
    normalized_soluble hR,mem_below,Set.mem_univ,true_and,and_assoc]

end TwoMarked.RealCount
