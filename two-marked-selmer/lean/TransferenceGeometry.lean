import TransferencePair
import TransferenceOrbit
import QuarticTensorDisc

/-! # The two bounded representatives through the medium-prime range -/

namespace TwoMarked.Orbit

open TwoMarked.QuarticGap TwoMarked.Flags Filter Topology

/-- Fourth root of the explicit constant in the entry estimate. -/
noncomputable def pairConstant (C : ℝ) :=
  ((10 : ℝ)^12 * 359424^6 * C^24)^((1 : ℝ)/4)

theorem distortion_scale {H A C z τ : ℝ} {p : ℕ} (hH : 0 < H)
    (h : H^(12-z) * A^4 ≤
      (10 : ℝ)^12 * (359424*(C * H^((1 : ℝ)/2+4*τ))^4)^6 * (p : ℝ)^2) :
    A ≤ pairConstant C * H^(z/4+24*τ) * (p : ℝ)^((1 : ℝ)/2) := by
  have hD : 0 ≤ pairConstant C := by unfold pairConstant; positivity
  have hD' : pairConstant C ^ 4 = (10 : ℝ)^12 * 359424^6 * C^24 := by
    unfold pairConstant
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hP : ((p : ℝ)^((1 : ℝ)/2))^4 = (p : ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/2*↑(4:ℕ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < H^(12-z))
  refine h.trans_eq ?_
  rw [mul_pow _ ((p : ℝ)^((1 : ℝ)/2)), hP, mul_pow (pairConstant C), hD']
  rw [mul_pow (359424:ℝ), mul_pow C, mul_pow (C^4), ← pow_mul, ← pow_mul]
  rw [← Real.rpow_mul_natCast hH.le, ← Real.rpow_mul_natCast hH.le]
  rw [show ((1 : ℝ)/2+4*τ) * ↑(4*6:ℕ) = (12-z)+(z/4+24*τ)*↑(4:ℕ) by ring,
    Real.rpow_add hH]
  ring

/-- The ordinary discriminant of the recovered Weierstrass model,
evaluated after extension of the integral tensor to the reals. -/
noncomputable def endpointDisc (B : Mat ℤ) : ℝ :=
  let d := label (toReal B)
  (weier d.1 d.2.1 d.2.2.1 d.2.2.2).Δ

theorem disc_le_quartic (B : Mat ℤ) (i : Fin 4) :
    |endpointDisc B| ≤ ‖disc (quarticOf (toReal B) i)‖ := by
  let d := label (toReal B)
  have h : label (toReal B) = (d.1,d.2.1,d.2.2.1,d.2.2.2) := rfl
  rw [disc_quarticOf h, Real.norm_eq_abs, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)

/-- Each transformed tensor integral in the opposite endpoint box
has controlled distortion without any root-separation input. -/
theorem bounded_pair {p : ℕ} {H C z τ : ℝ} {B B' : Mat ℤ} {g : Fin 4 → Small ℤ}
    (hp : p ≠ 0) (hH : 0 < H) (hd : ∀ i, |(g i).det| = p)
    (he : transform g B = (p : ℤ)^2 • B')
    (hb : ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (hb' : ∀ i j, |(B' i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (hΔ : H^(12-z) ≤ |endpointDisc B|) :
    paired p B (pairConstant C * H^(z/4+24*τ) * (p : ℝ)^((1 : ℝ)/2)) := by
  refine ⟨g,B',hd,he,?_⟩
  intro i j k
  apply distortion_scale hH
  refine le_trans ?_ (integral_pair_bound hp hd he hb hb' i j k)
  exact mul_le_mul_of_nonneg_right (hΔ.trans (disc_le_quartic B i)) (by positivity)

/-- A bounded source tensor has an integral opposite endpoint at one
prime in P with all four absolute determinants p. -/
def HasOpposite (P : Finset ℕ) (B : Mat ℤ) (U : ℝ) : Prop :=
  ∃ p ∈ P, p.Prime ∧ ∃ (g : Fin 4 → Small ℤ) (B' : Mat ℤ),
    (∀ i, |(g i).det| = p) ∧ transform g B = (p : ℤ)^2 • B' ∧
    (∀ i j, |(B' i j : ℝ)| ≤ U)

/-- The finite estimate for endpoint pairs. The incidence estimate
is used on the smaller tensor boxes via the lattice bound.
No flag, distortion, or derivative hypothesis on E is required. -/
theorem opposite_count1499 (P : Finset ℕ) (E : Finset (Mat ℤ)) {H C I β τ z : ℝ}
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : Incidence1499 P balancedFlags H β I)
    (hk : 2 * pairConstant C ≤ H^(β/100 - (z/4+24*τ)))
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (hΔ : ∀ B ∈ E, H^(12-z) ≤ |endpointDisc B|)
    (he : ∀ B ∈ E, HasOpposite P B (C * H^((1 : ℝ)/2+4*τ))) :
    (E.card : ℝ) / H^8 ≤ transferenceConstant C I * H^(-β/35976) := by
  refine paired_count1499 P E hH hC hi hβ hτ hcost hP hI hk hb ?_
  intro B hB
  obtain ⟨p,hp,hprime,g,B',hd,ht,hb'⟩ := he B hB
  exact ⟨p,hp,hprime,bounded_pair hprime.ne_zero (by linarith) hd ht (hb B hB) hb' (hΔ B hB)⟩
end TwoMarked.Orbit

#print axioms TwoMarked.Orbit.opposite_count1499

