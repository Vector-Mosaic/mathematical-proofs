import IncidenceGramCountBox
import TransferenceConic

/-!
# Rank-two count on the chart with nondegenerate first two rows

The leading minor reduces the shift to at most two integral coefficient
pairs. Each resulting conic has polynomial height. We therefore spend
ε/90 on the integral conic bound and retain the full exponent 13 + ε.
-/
noncomputable section
namespace TwoMarked.Incidence.Gram

open Finset
open scoped Classical

private theorem conic_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      ConicCost (Schur.weight R) (C * (R:ℝ)^ε) := by
  obtain ⟨K,hK,h⟩ := Conic.count (ε/90) (by positivity)
  refine ⟨K * (6*((10:ℝ)^9)^5)^(ε/90),by positivity,?_⟩
  intro R hR
  let W := 6*(10^9 * R^18)^5
  have hw : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by unfold W; positivity)
  have he : (W:ℤ) = 6*Schur.weight R^5 := by unfold W Schur.weight; push_cast; rfl
  have hk := h W hw
  have hs : K * (W:ℝ)^(ε/90) = K * (6*((10:ℝ)^9)^5)^(ε/90) * (R:ℝ)^ε := by
    unfold W
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_pow ((10:ℝ)^9),← pow_mul (R:ℝ) 18 5,← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (R:ℝ) (18*5),← Real.rpow_mul (by positivity),
      show (↑(18*5:ℕ):ℝ)*(ε/90) = ε by norm_num; ring, mul_assoc]
  rw [he,hs] at hk
  exact hk

theorem nice_count : BoxCount (fun X => RankLe 2 X ∧ Nice X) 13 := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := conic_budget hε
  refine ⟨2 * (4 + C) * 3^13, by positivity, ?_⟩
  intro r hr S hs
  let R := ⌊r⌋₊
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hr)
  have hR' : (R:ℝ) ≤ r := Nat.floor_le (zero_le_one.trans hr)
  have hb (X : IMat) (hX : X ∈ S) (i : Fin 4) : Schur.Bounded R (X i) := by
    intro j
    have hi : (X i j).natAbs ≤ R := Nat.le_floor (by simpa using (hs X hX).1 i j)
    simpa using Int.ofNat_le.mpr hi
  apply (integral_count hR (h R hR) (by positivity) S (fun X hX => ⟨hb X hX,(hs X hX).2⟩)).trans
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ : 4 + C*(R:ℝ)^ε ≤ (4+C)*r^ε := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hr hε.le))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR' hε.le) hC.le)
  have h₂ : 2*(R:ℝ)+1 ≤ 3*r := by linarith
  calc
    _ ≤ 2*((4+C)*r^ε)*(3*r)^13 := by gcongr
    _ = _ := by
      rw [Real.rpow_add hr₀,show r^(13:ℝ) = r^(13:ℕ) by norm_cast,mul_pow]
      ring

end TwoMarked.Incidence.Gram
#print axioms TwoMarked.Incidence.Gram.nice_count

