import OrbitBasic

/-! Explicit signed diagonal lifts for two-marked curves over the p-adics. -/
noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.LocalLift

section General
variable {K : Type} [NormedField K]

/-- Split off the first part of a factorization, without presupposing that
the given valuations are individually smaller than that of y. -/
lemma split {d y : K} (hy : y ≠ 0) (hd : ‖d‖ ≤ 1) (hy1 : ‖y‖ ≤ 1)
    {b : ℝ} (hb : b ≤ 1) (h : ‖d‖ * b ≤ ‖y‖) :
    ∃ u v : K, u * v = y ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
       ‖d / u‖ ≤ 1 ∧ b ≤ ‖v‖ := by
  rcases le_or_gt ‖d‖ ‖y‖ with hdy | hdy
  · exact ⟨y, 1, mul_one _, hy, one_ne_zero, hy1, (norm_one).le,
      by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy)).mpr hdy,
      by rwa [norm_one]⟩
  · have hdpos := (norm_nonneg y).trans_lt hdy
    have hd0 := norm_pos_iff.mp hdpos
    refine ⟨d, y / d, mul_div_cancel₀ y hd0, hd0, div_ne_zero hy hd0, hd, ?_, ?_, ?_⟩
    · rw [norm_div]; exact (div_le_one hdpos).mpr hdy.le
    · simp [hd0]
    · rw [norm_div, le_div_iff₀ hdpos, mul_comm]; exact h

theorem allocate {d e f y : K} (hy : y ≠ 0) (hy1 : ‖y‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) (hf : ‖f‖ ≤ 1)
    (h : ‖d‖ * (‖e‖ * ‖f‖) ≤ ‖y‖) :
    ∃ u v w : K, u * (v * w) = y ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
      ‖d/u‖ ≤ 1 ∧ ‖e/v‖ ≤ 1 ∧ ‖f/w‖ ≤ 1 := by
  obtain ⟨u,z,huz,hu,hz,hu1,hz1,hdu,hb⟩ :=
    split hy hd hy1 ((mul_le_of_le_one_right (norm_nonneg e) hf).trans he) h
  obtain ⟨v,w,hvw,hv,hw,hv1,hw1,hev,hfw⟩ := split hz he hz1 hf hb
  exact ⟨u,v,w,by rwa [hvw],hu,hv,hw,hu1,hv1,hw1,hdu,hev,
    by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hw)).mpr hfw⟩
end General

section Matrix
variable {K : Type} [Field K]
def slot (t : K) : Orbit.Small K := !![t,0;0,1]
def lift (u v w : K) : Fin 4 → Orbit.Small K :=
  ![slot (-1), slot u⁻¹, slot v⁻¹, slot w⁻¹]

lemma factor_lift (u v w : K) : factor (lift u v w) = -1 / (u * (v * w)) := by
  simp [factor, lift, slot, Matrix.det_fin_two, div_eq_mul_inv]
  ring

lemma pair_slots (u v : K) : pair (slot u) (slot v) =
    !![u*v,0,0,0; 0,u,0,0; 0,0,v,0; 0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pair, slot, hi, lo]

set_option maxHeartbeats 1000000 in
theorem normalized {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (a r s x : K) :
    transform (lift u v w) (CQ a r s x (u*(v*w))) =
      !![-1,0,0,0; 0,0,0,-1; 0,-w,-v,-((x-r)/u); -u,-((x-s)/v),-((x-(-r-s))/w),-a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transform, lift, pair_slots, CQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> ring

lemma curve_scale {a b r s x y : K} (h : curve a b r s x y) (m : K) :
    curve (m*a) (m^3*b) (m^2*r) (m^2*s) (m^2*x) (m^3*y) := by
  unfold curve at *
  linear_combination m^6 * h
end Matrix

variable {p : ℕ} [Fact p.Prime]

def integral (B : Mat ℚ_[p]) : Prop := ∀ i j, ‖B i j‖ ≤ 1

lemma add_le {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 :=
  (Padic.nonarchimedean _ _).trans (max_le hx hy)

lemma sub_le {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact add_le hx (by rwa [norm_neg])

lemma mul_le {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

lemma pow_le {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x^n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx

variable {a b r s x y : ℚ_[p]}

theorem zero_lift (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
    integral (B0 a b r s) := by
  have hrs := add_le hr hs
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B0, ha, hb, hr, hs, hrs]

theorem integral_lift (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hy0 : y ≠ 0) (hc : curve a b r s x y) :
    ∃ g : Fin 4 → Orbit.Small ℚ_[p], factor g = -1/y ∧ factor g ≠ 0 ∧
      integral (transform g (CQ a r s x y)) := by
  have hr' : ‖-r-s‖ ≤ 1 := sub_le (by rwa [norm_neg]) hs
  have h : ‖x-r‖ * (‖x-s‖ * ‖x-(-r-s)‖) ≤ ‖y‖ := by
    rw [← norm_mul, ← norm_mul, ← mul_assoc, ← show _ = _ from hc,
      show y^2+(a*x+b)*y = y*(y+(a*x+b)) by ring, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (add_le hy (add_le (mul_le ha hx) hb))
  obtain ⟨u,v,w,hf,hu,hv,hw,hu1,hv1,hw1,h1,h2,h3⟩ :=
    allocate hy0 hy (sub_le hx hr) (sub_le hx hs) (sub_le hx hr') h
  refine ⟨lift u v w, by rw [factor_lift, hf], ?_, ?_⟩
  · rw [factor_lift, hf]; exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy0
  · rw [← hf, normalized hu hv hw]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [-norm_div, ha, hu1, hv1, hw1, h1, h2, h3]

end TwoMarked.LocalLift
