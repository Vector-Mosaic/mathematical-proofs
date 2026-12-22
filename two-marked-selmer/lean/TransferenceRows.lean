import TransferenceEndpoint

/-! # From determinant-p endpoint matrices to balanced flags -/

namespace TwoMarked.Flags

open TwoMarked.Transference Finset
open scoped Classical
variable {p : ℕ}

/-- Cramer's rule on the row lattice. -/
theorem row_span (M : Rows) (v : Row) (hd : |wedge (M 0) (M 1)| = p)
    (hp : 0 < p) (h : ∀ i, (p : ℤ) ∣ wedge (M i) v) :
    ∃ u : Row, ∀ j, v j = ∑ i, u i * M i j := by
  let d := wedge (M 0) (M 1)
  have hd' : |d| = (p : ℤ) := hd
  have hne : d ≠ 0 := by
    have h' : 0 < (p : ℤ) := by exact_mod_cast hp
    exact abs_pos.mp (hd'.symm ▸ h')
  have hv₀ : d ∣ wedge (M 0) v := by rw [← abs_dvd, hd']; exact h 0
  have hv₁ : d ∣ wedge (M 1) v := by rw [← abs_dvd, hd']; exact h 1
  obtain ⟨c,hc⟩ := hv₀
  obtain ⟨b,hb⟩ := hv₁
  refine ⟨![-b,c], ?_⟩
  intro j
  apply mul_left_cancel₀ hne
  rw [Fin.sum_univ_two, mul_add, ← mul_assoc, ← mul_assoc]
  change d * v j = d * (-b) * M 0 j + d * c * M 1 j
  rw [mul_neg, ← hb, ← hc]
  fin_cases j <;> simp [d, wedge] <;> ring

/-- Any two vectors reducing into the same projective line have
determinant divisible by p. -/
theorem common_line (a : Option (ZMod p)) (u v : Row)
    (hu : (p : ℤ) ∣ wedge (line a) u)
    (hv : (p : ℤ) ∣ wedge (line a) v) :
    (p : ℤ) ∣ wedge u v := by
  cases a with
  | none =>
    simp [line,wedge] at hu hv
    exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_right hv _)
  | some t =>
    simp [line,wedge] at hu hv
    convert dvd_sub (dvd_mul_of_dvd_right hv (u 0)) (dvd_mul_of_dvd_left hu (v 0))
      using 1
    unfold wedge
    ring

/-- Given a line and the two rows of its lattice, some smaller nonzero
vector would force a determinant of nonzero magnitude less than p. -/
theorem row_lower {B : ℝ} (M : Rows) (v : Row)
    (hd : |wedge (M 0) (M 1)| = p)
    (hp : 0 < p) (h : ∀ i, (p : ℤ) ∣ wedge (M i) v) (hv : v ≠ 0)
    (hb : ∀ i j, |(M i j : ℝ)| ≤ B) :
    (p : ℝ) ≤ 2 * B * Real.sqrt ((v 0 : ℝ)^2 + (v 1 : ℝ)^2) := by
  obtain ⟨i, hi⟩ : ∃ i, wedge (M i) v ≠ 0 := by
    by_contra! hzero
    have hne : wedge (M 0) (M 1) ≠ 0 := abs_pos.mp (by rw [hd]; exact_mod_cast hp)
    apply hv
    funext j
    apply mul_left_cancel₀ hne
    rw [Pi.zero_apply, mul_zero]
    have he : wedge (M 0) (M 1) * v j =
        wedge (M 0) v * M 1 j - wedge (M 1) v * M 0 j := by
      fin_cases j <;> simp [wedge] <;> ring
    rw [he,hzero,hzero]
    ring
  have h₁ : (p : ℤ) ≤ |wedge (M i) v| :=
    Int.le_of_dvd (abs_pos.mpr hi) (by rw [dvd_abs]; exact h i)
  let R := Real.sqrt ((v 0 : ℝ)^2 + (v 1 : ℝ)^2)
  have hR : ∀ j, |(v j : ℝ)| ≤ R := by
    intro j
    unfold R
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    fin_cases j
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    (p : ℝ) ≤ |(wedge (M i) v : ℝ)| := by exact_mod_cast h₁
    _ ≤ |(M i 0 : ℝ)| * |(v 1 : ℝ)| + |(M i 1 : ℝ)| * |(v 0 : ℝ)| := by
      rw [wedge, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← abs_mul, ← abs_mul]
      exact abs_sub _ _
    _ ≤ B * R + B * R := by
      have hB := (abs_nonneg _).trans (hb i 0)
      exact add_le_add (mul_le_mul (hb i 0) (hR 1) (abs_nonneg _) hB)
        (mul_le_mul (hb i 1) (hR 0) (abs_nonneg _) hB)
    _ = _ := by rw [← two_mul, ← mul_assoc]

/-- Multilinear expansion of a tensor evaluated on four row combinations. -/
theorem eval_combine (v : Vec 16) (M : Fin 4 → Rows) (u w : Inputs)
    (hw : ∀ i j, w i j = ∑ a, u i a * M i a j) :
    eval v w = ∑ b : Fin 4 → Fin 2,
      (∏ i, u i (b i)) * eval v (fun i => M i (b i)) := by
  unfold eval
  simp_rw [hw, Fintype.prod_sum, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => ?_))
  rw [prod_mul_distrib]
  ring

theorem valued {v : Vec 16} {M : Fin 4 → Rows} {y : Inputs}
    (hp : 0 < p) (hd : ∀ i, |wedge (M i 0) (M i 1)| = p)
    (hc : ∀ b : Fin 4 → Fin 2, (p : ℤ)^2 ∣ eval v (fun i => M i (b i)))
    (hy : ∀ i j, (p : ℤ) ∣ wedge (M i j) (y i)) :
    (p : ℤ)^2 ∣ eval v y := by
  choose u hu using fun i => row_span (M i) (y i) (hd i) hp (hy i)
  rw [eval_combine v M u y hu]
  exact dvd_sum (fun b _ => dvd_mul_of_dvd_right (hc b) _)

theorem eval_weight (v : Vec 16) (y : Inputs) (a : Fin 4 → ℤ) :
    eval v (fun i j => a i * y i j) = (∏ i, a i) * eval v y := by
  unfold eval
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib]
  ring

/-- The flag cut out by the rows of the endpoint transformation
lies in the squared-value kernel. -/
theorem endpoint_mem {v : Vec 16} {ℓ : Flag p} {M : Fin 4 → Rows}
    (hp : 0 < p) (hd : ∀ i, |wedge (M i 0) (M i 1)| = p)
    (hc : ∀ b : Fin 4 → Fin 2, (p : ℤ)^2 ∣ eval v (fun i => M i (b i)))
    (hl : ∀ i j, (p : ℤ) ∣ wedge (lift ℓ i) (M i j)) :
    v ∈ L ℓ := by
  have hr (i : Fin 4) (j : Fin 2) : (p : ℤ) ∣ wedge (M i j) (lift ℓ i) := by
    rw [show wedge (M i j) (lift ℓ i) = -wedge (lift ℓ i) (M i j) by unfold wedge; ring]
    exact dvd_neg.mpr (hl i j)
  refine mem_L.mpr ⟨valued hp hd hc hr, ?_⟩
  intro k
  let c : Fin 4 → ℤ := fun i => if i = k then (p : ℤ) else 1
  let y : Inputs := fun i j => c i * tangent ℓ k i j
  have hy (i : Fin 4) (j : Fin 2) : (p : ℤ) ∣ wedge (M i j) (y i) := by
    by_cases e : i = k
    · subst i
      refine ⟨wedge (M k j) (alt ℓ k), ?_⟩
      simp [wedge, y, c, tangent]
      ring
    · simpa [wedge,y,c,tangent,e] using hr i j
  have he := valued hp hd hc hy
  have hprod : (∏ i, c i) = (p : ℤ) := by simp [c]
  unfold y at he
  rw [eval_weight, hprod, sq] at he
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)).mp he

/-- One common normalized flag for the four rows, including balance.
The entry bound is expressed as the scale comparison actually needed,
so an operator-norm bound may be used without choosing singular vectors. -/
theorem endpoint_flag [Fact p.Prime] {v : Vec 16} {M : Fin 4 → Rows} {B : ℝ}
    (hd : ∀ i, |wedge (M i 0) (M i 1)| = p)
    (hc : ∀ b : Fin 4 → Fin 2, (p : ℤ)^2 ∣ eval v (fun i => M i (b i)))
    (hb : ∀ i j k, |(M i j k : ℝ)| ≤ B)
    (hsmall : 2 * B * (p : ℝ)^((49 : ℝ)/100) ≤ p) :
    ∃ ℓ : Flag p, Balanced ℓ ∧ v ∈ L ℓ := by
  have hp := (Fact.out : p.Prime).pos
  have hex (i : Fin 4) := row_direction (p := p) (M i)
    (by rw [← dvd_abs, hd i])
  choose ℓ hℓ using hex
  refine ⟨ℓ, ?_, endpoint_mem hp hd hc hℓ⟩
  intro i x hx hx'
  have hxw (j : Fin 2) : (p : ℤ) ∣ wedge (M i j) x :=
    common_line (ℓ i) (M i j) x (hℓ i j) hx'
  have hbound := row_lower (M i) x (hd i) hp hxw hx (hb i)
  have hB : 0 < B := by
    have hb' : 0 ≤ B := (abs_nonneg _).trans (hb i 0 0)
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    rcases hb'.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_mul] at hbound
      exact (hp'.not_ge hbound).elim
    · exact h
  exact le_of_mul_le_mul_left (hsmall.trans hbound) (by positivity)

end TwoMarked.Flags

#print axioms TwoMarked.Flags.endpoint_flag

