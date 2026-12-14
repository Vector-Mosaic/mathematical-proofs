module

public import PrimeTwists.FermatDescent

@[expose] public section

/-!
# Rational chains of successive two-isogeny parameters

The coefficients are those of an equation with distinguished two-torsion
point at the origin. Choosing a rational square root of the linear
coefficient gives the next pair of parameters. For a nonsingular equation
four such choices would produce a prohibited rational Fermat solution.
-/

namespace PrimeTwists.IsogenyChain

/-- The length counts square-root choices after the distinguished
rational two-torsion point has been fixed. -/
def Chain (a b : ℚ) : ℕ → Prop
  | 0 => True
  | n + 1 => ∃ d : ℚ, d ^ 2 = b ∧ Chain (a + 6 * d) (4 * d * (a + 2 * d)) n

@[simp] theorem Chain.zero (a b : ℚ) : Chain a b 0 := by
  rw [Chain]
  trivial

theorem Chain.succ_iff {a b : ℚ} {n : ℕ} :
    Chain a b (n + 1) ↔ ∃ d : ℚ, d ^ 2 = b ∧ Chain (a + 6 * d) (4 * d * (a + 2 * d)) n := by
  rw [Chain]

/-- Nonsingularity persists for either choice of square root. -/
theorem nonsingular_step {a b d : ℚ} (hb : b ≠ 0) (ha : a ^ 2 ≠ 4 * b)
    (hd : d ^ 2 = b) :
    4 * d * (a + 2 * d) ≠ 0 ∧ (a + 6 * d) ^ 2 ≠ 4 * (4 * d * (a + 2 * d)) := by
  have hd0 : d ≠ 0 := fun h => hb (by rw [← hd, h]; norm_num)
  rw [← hd] at ha
  constructor
  · apply mul_ne_zero (mul_ne_zero (by norm_num) hd0)
    intro h
    apply ha
    linear_combination (a - 2 * d) * h
  · intro h
    have hsq : (a - 2 * d) ^ 2 = 0 := by linear_combination h
    apply ha
    linear_combination (a + 2 * d) * (sq_eq_zero_iff.mp hsq)

/-- With u = e/(2d), the relation e² = 4d(a+2d) becomes d u² = a+2d. -/
private theorem normalized {a d e : ℚ} (hd : d ≠ 0)
    (he : e ^ 2 = 4 * d * (a + 2 * d)) :
    d * (e / (2 * d)) ^ 2 = a + 2 * d := by
  field_simp
  linear_combination he

/-- Two consecutive steps give the same relation between every adjacent
pair of normalized ratios, with no denominator on the right. -/
private theorem adjacent {a d e f : ℚ} (hd : d ≠ 0) (he : e ≠ 0)
    (he' : e ^ 2 = 4 * d * (a + 2 * d))
    (hf' : f ^ 2 = 4 * e * (a + 6 * d + 2 * e)) :
    2 * (e / (2 * d)) * (f / (2 * e)) ^ 2 = (e / (2 * d) + 2) ^ 2 := by
  let u := e / (2 * d)
  let v := f / (2 * e)
  have hu : d * u ^ 2 = a + 2 * d := normalized hd he'
  have hv : e * v ^ 2 = a + 6 * d + 2 * e := normalized he hf'
  have hdu : 2 * d * u = e := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hd)
  change 2 * u * v ^ 2 = (u + 2) ^ 2
  apply mul_left_cancel₀ hd
  linear_combination (v ^ 2 - 2) * hdu + hv - hu

/-- Choosing x = (u+2)/(2v) fixes its sign as well as its square. -/
private theorem half_square {u v : ℚ} (hv : v ≠ 0)
    (h : 2 * u * v ^ 2 = (u + 2) ^ 2) :
    ∃ x : ℚ, u = 2 * x ^ 2 ∧ x * v = x ^ 2 + 1 := by
  let x := (u + 2) / (2 * v)
  have hx : u = 2 * x ^ 2 := by
    dsimp [x]
    field_simp
    linear_combination h
  have hxv : 2 * x * v = u + 2 := by
    dsimp [x]
    field_simp
  refine ⟨x, hx, ?_⟩
  linear_combination (hxv + hx) / 2

/-- Three transitions between four successive roots are impossible.
Only the initial equation needs a nonsingularity hypothesis. -/
theorem no_recurrence
    {a₀ d₀ a₁ d₁ a₂ d₂ d₃ : ℚ}
    (hd₀ : d₀ ≠ 0) (ha₀ : a₀ ^ 2 ≠ 4 * d₀ ^ 2)
    (ha₁ : a₁ = a₀ + 6 * d₀) (hd₁ : d₁ ^ 2 = 4 * d₀ * (a₀ + 2 * d₀))
    (ha₂ : a₂ = a₁ + 6 * d₁) (hd₂ : d₂ ^ 2 = 4 * d₁ * (a₁ + 2 * d₁))
    (hd₃ : d₃ ^ 2 = 4 * d₂ * (a₂ + 2 * d₂)) : False := by
  subst a₂ a₁
  obtain ⟨hb₁, hn₁⟩ := nonsingular_step (pow_ne_zero 2 hd₀) ha₀ rfl
  obtain ⟨hb₂, hn₂⟩ := nonsingular_step hb₁ hn₁ hd₁
  obtain ⟨hb₃, _⟩ := nonsingular_step hb₂ hn₂ hd₂
  have h₁ : d₁ ≠ 0 := fun h => hb₁ (by rw [← hd₁, h]; norm_num)
  have h₂ : d₂ ≠ 0 := fun h => hb₂ (by rw [← hd₂, h]; norm_num)
  have h₃ : d₃ ≠ 0 := fun h => hb₃ (by rw [← hd₃, h]; norm_num)
  obtain ⟨x, hx, hxv⟩ := half_square (div_ne_zero h₂ (mul_ne_zero two_ne_zero h₁))
    (adjacent hd₀ h₁ hd₁ hd₂)
  obtain ⟨y, hy, _⟩ := half_square (div_ne_zero h₃ (mul_ne_zero two_ne_zero h₂))
    (adjacent h₁ h₂ hd₂ hd₃)
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hxv
  have hx1 : x ^ 2 = 1 := by
    apply fermat_descent x y hx0
    rw [eq_div_iff (mul_ne_zero two_ne_zero hx0)]
    rw [hy] at hxv
    linear_combination hxv
  have he := normalized hd₀ hd₁
  rw [hx, hx1] at he
  apply ha₀
  linear_combination -(a₀ + 2 * d₀) * he

/-- Any chain of length at least four has an impossible initial segment. -/
theorem no_chain
    {a b : ℚ} {n : ℕ} (hb : b ≠ 0) (ha : a ^ 2 ≠ 4 * b) (hn : 4 ≤ n) :
    ¬ Chain a b n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  obtain ⟨d₀, hd₀, h₁⟩ := Chain.succ_iff.mp h
  obtain ⟨d₁, hd₁, h₂⟩ := Chain.succ_iff.mp h₁
  obtain ⟨d₂, hd₂, h₃⟩ := Chain.succ_iff.mp h₂
  obtain ⟨d₃, hd₃, _⟩ := Chain.succ_iff.mp h₃
  have h₀ : d₀ ≠ 0 := fun h => hb (by rw [← hd₀, h]; norm_num)
  rw [← hd₀] at ha
  exact no_recurrence h₀ ha rfl hd₁ rfl hd₂ hd₃

#print axioms Chain
#print axioms Chain.zero
#print axioms Chain.succ_iff
#print axioms nonsingular_step
#print axioms no_recurrence
#print axioms no_chain

end PrimeTwists.IsogenyChain
