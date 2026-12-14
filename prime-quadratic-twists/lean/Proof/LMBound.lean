import LMGamma
import LMZeta
import LMChange

/-!
# Vertical bounds uniform in the character and modulus

For a primitive character, partial summation controls the right half
and the functional equation gives the other half. The reflected zeta
pole at zero is handled by compactness for the single character of
level one. The level-change factors then cost at most the cube of the
ratio of the levels, preserving the fourth-power bound.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter DirichletCharacter
open scoped Classical Topology Real

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}

private theorem level_right (h : χ ≠ 1) (hs : 1/2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 2 * (q : ℝ) * ‖s‖ := by
  have ht : 0 < s.re := by linarith
  refine (χ.norm_LFunction_le_level_mul_norm_div_re h ht).trans ?_
  rw [div_le_iff₀ ht]
  nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) * ‖s‖ by positivity)
    (show 0 ≤ 2 * s.re - 1 by linarith)]

private theorem primitive_ne_principal (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro he
  apply hq
  exact hχ.symm.trans (by rw [he, conductor_one])

private theorem exp_sq (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

private theorem norm_regL_right (hχ : χ.IsPrimitive) (hs : 1/2 ≤ s.re) :
    ‖regL χ s‖ ≤ 3 * (q : ℝ) * Real.exp (2 * ‖s‖) := by
  have ht := Real.add_one_le_exp ‖s‖
  rw [exp_sq]
  by_cases hq : q = 1
  · subst q
    rw [Subsingleton.elim χ 1, Nat.cast_one, mul_one]
    refine (norm_regL_zeta hs).trans ?_
    rw [add_comm 1]
    gcongr
  have hn := primitive_ne_principal χ hχ hq
  have h₁ : ‖s - 1‖ ≤ Real.exp ‖s‖ :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact ht)
  have h₂ : ‖s‖ ≤ Real.exp ‖s‖ := by linarith
  rw [regL_of_ne_principal χ hn, norm_mul]
  calc
    _ ≤ Real.exp ‖s‖ * (2 * (q : ℝ) * ‖s‖) :=
      mul_le_mul h₁ (level_right χ hn hs) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp ‖s‖ * (3 * (q : ℝ) * Real.exp ‖s‖) := by gcongr; norm_num
    _ = _ := by ring

private theorem dual_L_bound (hχ : χ.IsPrimitive) (hs : s.re ≤ 1/2)
    (ha : q ≠ 1 ∨ 1 ≤ ‖s‖) :
    ‖χ⁻¹.LFunction (1 - s)‖ ≤ 12 * (q : ℝ) * Real.exp (2 * ‖s‖) := by
  have ht : 1/2 ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
  have hs' : ‖1 - s‖ ≤ Real.exp ‖s‖ :=
    (norm_sub_le _ _).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
  by_cases hq : q = 1
  · have hnorm := ha.resolve_left (not_not.mpr hq)
    have hn : 1 - s ≠ 1 := by
      intro he
      have hz : s = 0 := sub_eq_self.mp he
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    subst q
    rw [Subsingleton.elim χ⁻¹ 1, Nat.cast_one, mul_one]
    have hsz : ‖(1 - s) - 1‖ = ‖s‖ := by rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    have hstep : 1 + ‖1 - s‖ ≤ 2 * Real.exp ‖s‖ := by
      linarith [Real.one_le_exp (norm_nonneg s)]
    calc
      _ ≤ ‖regL (1 : DirichletCharacter ℂ 1) (1 - s)‖ := by
        rw [regL_of_ne_one _ hn, norm_mul, hsz]
        exact le_mul_of_one_le_left (norm_nonneg _) hnorm
      _ ≤ 3 * (1 + ‖1 - s‖) ^ 2 := norm_regL_zeta ht
      _ ≤ 3 * (2 * Real.exp ‖s‖) ^ 2 := by gcongr
      _ = _ := by rw [exp_sq]; ring
  have hn : χ⁻¹ ≠ 1 := mt inv_eq_one.mp (primitive_ne_principal χ hχ hq)
  refine (level_right χ⁻¹ hn ht).trans ?_
  have he : ‖1 - s‖ ≤ Real.exp (2 * ‖s‖) :=
    hs'.trans (Real.exp_le_exp.mpr (by linarith [norm_nonneg s]))
  gcongr
  norm_num

/-- A single constant works for every primitive conductor, including one. -/
theorem primitive_regL_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m), ψ.IsPrimitive →
      ∀ s : ℂ, -2 ≤ s.re → ‖regL ψ s‖ ≤ A * (m : ℝ) ^ 4 * Real.exp (5 * ‖s‖) := by
  obtain ⟨C, hC, hK⟩ := K_strip
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_regL (1 : DirichletCharacter ℂ 1)).continuous.continuousOn
  let A := max (max 3 D) (12 * C)
  have hA₁ : 3 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : D ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA₃ : 12 * C ≤ A := le_max_right _ _
  have hA : 0 < A := by linarith
  refine ⟨A, hA, ?_⟩
  intro m hm ψ hψ z hl
  have hm₁ : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr NeZero.one_le
  rcases le_total (1/2) z.re with hz | hz
  · refine (norm_regL_right ψ hψ hz).trans ?_
    have hm₄ : (m : ℝ) ≤ m ^ 4 := le_self_pow₀ hm₁ (by decide)
    gcongr
    norm_num
  by_cases ha : m ≠ 1 ∨ 1 ≤ ‖z‖
  · have h₀ : z ≠ 0 ∨ m ≠ 1 := by
      rcases ha with h | h
      · exact .inr h
      · exact .inl (fun he => by rw [he, norm_zero] at h; norm_num at h)
    have hpow : ‖(m : ℂ) ^ ((1 : ℂ) / 2 - z)‖ ≤ (m : ℝ) ^ 3 := by
      rw [norm_natCast_cpow_of_pos (NeZero.pos m), ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hm₁
      norm_num
      linarith
    have hK' := hK ψ.Even z (by linarith) hz
    have hL := dual_L_bound ψ hψ hz ha
    rw [regL_reflect_LFunction ψ hψ hz h₀, norm_mul, norm_mul, norm_mul,
      norm_rootNumber hψ, mul_one]
    calc
      _ ≤ C * Real.exp (3 * ‖z‖) * (m : ℝ) ^ 3 *
          (12 * (m : ℝ) * Real.exp (2 * ‖z‖)) := by gcongr
      _ = (12 * C) * (m : ℝ) ^ 4 * Real.exp (5 * ‖z‖) := by
        rw [show 5 * ‖z‖ = 3 * ‖z‖ + 2 * ‖z‖ by ring, Real.exp_add]
        ring
      _ ≤ _ := by gcongr
  push Not at ha
  obtain ⟨rfl, hz'⟩ := ha
  rw [Subsingleton.elim ψ 1, Nat.cast_one, one_pow, mul_one]
  refine (hD z ?_).trans (hA₂.trans
    (le_mul_of_one_le_right hA.le (Real.one_le_exp (by positivity))))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz'.le

/-- In fact the fourth-power estimate holds without an upper bound on Re s. -/
theorem regL_bound_half_plane :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), -2 ≤ s.re → ‖regL χ s‖ ≤ A * (q : ℝ) ^ 4 * Real.exp (5 * ‖s‖) := by
  obtain ⟨A, hA, h⟩ := primitive_regL_bound
  refine ⟨A, hA, ?_⟩
  intro q hq χ s hs
  let m := χ.conductor
  have hm : m ∣ q := χ.conductor_dvd_level
  let : NeZero m := ⟨χ.conductor_ne_zero⟩
  have hdiv := norm_regL_changeLevel χ.primitiveCharacter hm hs
  rw [changeLevel_primitiveCharacter] at hdiv
  have hp := h m χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs
  have hd : 1 ≤ ((q / m : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hm) (NeZero.pos m))
  have hmul : (m : ℝ) * ((q / m : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hm
  refine hdiv.trans ?_
  calc
    _ ≤ A * (m : ℝ) ^ 4 * Real.exp (5 * ‖s‖) * ((q / m : ℕ) : ℝ) ^ 4 := by gcongr; norm_num
    _ = A * ((m : ℝ) * ((q / m : ℕ) : ℝ)) ^ 4 * Real.exp (5 * ‖s‖) := by ring
    _ = _ := by rw [hmul]

/-- Uniform estimate on the strip used for contour deformation. -/
theorem regL_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), -2 ≤ s.re → s.re ≤ 400 →
        ‖regL χ s‖ ≤ C * (q : ℝ) ^ 5 * Real.exp (C * ‖s‖) := by
  obtain ⟨A, hA, ha⟩ := regL_bound_half_plane
  refine ⟨max A 5, by positivity, ?_⟩
  intro q hq χ s hs _
  have hq' : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  refine (ha q χ s hs).trans ?_
  gcongr
  · exact le_max_left _ _
  · norm_num
  · exact le_max_right _ _

#print axioms primitive_regL_bound
#print axioms regL_bound_half_plane
#print axioms regL_bound

end PrimeTwists.Moment
