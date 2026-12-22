import TransferenceQuarticBasic

/-! # Bounds for shears and for the discriminant near a double root -/

namespace TwoMarked.QuarticGap
variable {K : Type} [NormedField K]

private theorem num_aux (n : ℕ) [n.AtLeastTwo] :
    ‖(OfNat.ofNat n : K)‖ ≤ (OfNat.ofNat n : ℝ) := by
  rw [← Nat.cast_ofNat (R:=K), ← Nat.cast_ofNat (R:=ℝ)]
  simpa only [norm_one, mul_one] using Nat.norm_cast_le (α:=K) (OfNat.ofNat n : ℕ)

private theorem pow_aux {a : K} {c : ℝ} (k : ℕ) (ha : ‖a‖ ≤ c) :
    ‖a^k‖ ≤ c^k := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha k

private def major (f : Q K) : K :=
  256*f.a^2*f.e^3 - 192*f.a*f.b*f.d*f.e^2 - 128*f.a*f.c^2*f.e^2
  + 144*f.a*f.c*f.d^2*f.e - 27*f.a*f.d^4 + 144*f.b^2*f.c*f.e^2
  - 6*f.b^2*f.d^2*f.e - 80*f.b*f.c^2*f.d*f.e + 18*f.b*f.c*f.d^3
  + 16*f.c^4*f.e - 4*f.c^3*f.d^2

private def minor (f : Q K) : K :=
  27*f.b^2*f.e^2 - 18*f.b*f.c*f.d*f.e + 4*f.b*f.d^3 + 4*f.c^3*f.e - f.c^2*f.d^2

/-- Every term contains the leading coefficient or the square of the next.
After a shear these are precisely the coefficients made small by the
transformation equation. -/
theorem disc_norm_bound {f : Q K} {C : ℝ} (hf : CoeffBound f C) :
    ‖disc f‖ ≤ ‖f.a‖ * (1015*C^5) + ‖f.b‖^2 * (54*C^4) := by
  have heq : disc f = f.a * major f - f.b^2 * minor f := by unfold disc major minor; ring
  obtain ⟨ha,hb,hc,hd,he⟩ := hf
  have h₁ : ‖major f‖ ≤ 1015 * C^5 := by
    unfold major
    calc
      _ ≤ 256*C^2*C^3 + 192*C*C*C*C^2 + 128*C*C^2*C^2 +
          144*C*C*C^2*C + 27*C*C^4 + 144*C^2*C*C^2 +
          6*C^2*C^2*C + 80*C*C^2*C*C + 18*C*C*C^3 +
          16*C^4*C + 4*C^3*C^2 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_sub_le_of_le | apply norm_mul_le_of_le | apply pow_aux | apply num_aux
      _ = _ := by ring
  have h₂ : ‖minor f‖ ≤ 54 * C^4 := by
    unfold minor
    calc
      _ ≤ 27*C^2*C^2 + 18*C*C*C*C + 4*C*C^3 + 4*C^3*C + C^2*C^2 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_sub_le_of_le | apply norm_mul_le_of_le | apply pow_aux | apply num_aux
      _ = _ := by ring
  rw [heq]
  exact norm_sub_le_of_le (norm_mul_le_of_le le_rfl h₁)
    (norm_mul_le_of_le (norm_pow _ _).le h₂)

theorem shear_bound {f : Q K} {C : ℝ} {u : K} (hf : CoeffBound f C) (hu : ‖u‖ ≤ 1) :
    CoeffBound (shear f u) (10*C) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hf
  have hC := (norm_nonneg _).trans ha
  unfold CoeffBound shear
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ C + C*1 + C*1^2 + C*1^3 + C*1^4 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_mul_le_of_le | apply pow_aux
      _ ≤ _ := by linarith
  · calc
      _ ≤ C + 2*C*1 + 3*C*1^2 + 4*C*1^3 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_mul_le_of_le | apply pow_aux | apply num_aux
      _ = _ := by ring
  · calc
      _ ≤ C + 3*C*1 + 6*C*1^2 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_mul_le_of_le | apply pow_aux | apply num_aux
      _ = _ := by ring
  · calc
      _ ≤ C + 4*C*1 := by
        repeat' first | assumption | apply norm_add_le_of_le | apply norm_mul_le_of_le | apply num_aux
      _ ≤ _ := by linarith
  · linarith

variable [CharZero K] {C : ℝ} {m : Orbit.Small K} {f g : Q K}

/-- A single chart suffices when (0,0) is a largest entry. -/
theorem pivot_norm_bound (h : Transforms m f g) (hd : m.det ≠ 0)
    (hf : CoeffBound f C) (hg : CoeffBound g C)
    (hmax : ∀ i j, ‖m i j‖ ≤ ‖m 0 0‖) :
    ‖disc f‖ * ‖m 0 0‖^4 ≤ (10 : ℝ)^12 * C^6 * ‖m.det‖^2 := by
  have ha : 0 < ‖m 0 0‖ := by
    by_contra! he
    have hz (i j : Fin 2) := norm_le_zero_iff.mp ((hmax i j).trans he)
    apply hd
    simp [Matrix.det_fin_two,hz]
  have hC := (norm_nonneg _).trans hf.1
  let u := m 0 1 / m 0 0
  let v := m 1 0 / m 0 0
  let F := shear f u
  have hu : ‖u‖ ≤ 1 := by
    unfold u; rw [norm_div]
    exact (div_le_one ha).mpr (hmax _ _)
  have hv : ‖v‖ ≤ 1 := by
    unfold v; rw [norm_div]
    exact (div_le_one ha).mpr (hmax _ _)
  obtain ⟨h₁,h₂⟩ := shear_terms h hd (norm_pos_iff.mp ha)
  have hα : ‖F.a‖ * ‖m 0 0‖^4 ≤ ‖m.det‖^2 * C := by
    rw [← norm_pow, ← norm_mul, h₁, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hg.1 (by positivity)
  have hb : ‖g.b - 4 * v * g.a‖ ≤ 5*C := by
    calc
      _ ≤ C + 4*1*C := norm_sub_le_of_le hg.2.1 (norm_mul_le_of_le
        (norm_mul_le_of_le (num_aux 4) hv) hg.1)
      _ = _ := by ring
  have hβ : ‖F.b‖^2 * ‖m 0 0‖^4 ≤ (‖m.det‖ * (5*C))^2 := by
    rw [show ‖m 0 0‖^4 = (‖m 0 0‖^2)^2 by ring, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← norm_pow, ← norm_mul, h₂, norm_mul]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hbase := disc_norm_bound (shear_bound hf hu)
  rw [shear_disc] at hbase
  calc
    _ ≤ (‖F.a‖ * (1015*(10*C)^5) + ‖F.b‖^2 * (54*(10*C)^4)) * ‖m 0 0‖^4 :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = ‖F.a‖ * ‖m 0 0‖^4 * (1015*(10*C)^5) +
        ‖F.b‖^2 * ‖m 0 0‖^4 * (54*(10*C)^4) := by ring
    _ ≤ (‖m.det‖^2 * C) * (1015*(10*C)^5) +
        (‖m.det‖ * (5*C))^2 * (54*(10*C)^4) :=
      add_le_add (mul_le_mul_of_nonneg_right hα (by positivity))
        (mul_le_mul_of_nonneg_right hβ (by positivity))
    _ = 115000000 * C^6 * ‖m.det‖^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TwoMarked.QuarticGap

