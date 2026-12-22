import LocalLift

/-!
We bypass the formal group at infinity. In completed coordinates let Y²=G(x)
and T=G'/2. The x-coordinate u of a half has T(u)²=G(u)(8u+4x+c).
On setting u=4xt the equation reduces to a monic quartic congruent to t⁴-t³
provided ‖16x‖>1, also at the prime 2.
-/
noncomputable section
namespace TwoMarked.LocalLift

open Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma quartic_hensel (q A B C' : ℤ_[p]) (hq : ‖q‖ < 1) :
    ∃ t : ℤ_[p], ‖t‖ = 1 ∧ t^4-t^3 - q*(A*t^2+B*t+C') = 0 := by
  let f : Polynomial ℤ_[p] := X^4-X^3-C q*(C A*X^2+C B*X+C C')
  have h0 : f.aeval (1 : ℤ_[p]) = -q*(A+B+C') := by
    simp [f]
  have h1 : f.derivative.aeval (1 : ℤ_[p]) = 1 + -(q*(2*A+B)) := by
    simp [f]; ring
  have hsmall (a : ℤ_[p]) : ‖q*a‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hq
  have hd : ‖f.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [h1, PadicInt.norm_add_eq_max_of_ne, norm_one, norm_neg, max_eq_left (hsmall _).le]
    rw [norm_one, norm_neg]; exact (hsmall _).ne'
  have hh : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [h0, hd, one_pow, neg_mul, norm_neg]
    exact hsmall _
  obtain ⟨z,hz,hz1,-⟩ := hensels_lemma hh
  rw [hd] at hz1
  refine ⟨z, ?_, ?_⟩
  · have h : ‖z + -1‖ < ‖(-1 : ℤ_[p])‖ := by simpa [sub_eq_add_neg] using hz1
    simpa using (PadicInt.norm_eq_of_norm_add_lt_right h)
  · simpa [f] using hz

section Field
variable {K : Type} [Field K]
def G (c d e x : K) := 4*x^3 + c*x^2 + 2*d*x + e
def T (c d x : K) := 6*x^2 + c*x + d

lemma quartic_identity {c d e x t : K} [CharZero K] (hx : x ≠ 0)
    (h : let q := (16*x)⁻¹
         t^4 - t^3 - q*((c+16*d*q)*t^2+(8*d*q+128*e*q^2)*t+
         (64*(c*e-d^2)*q^3+16*e*q^2)) = 0) :
    T c d (4*x*t) ^ 2 = G c d e (4*x*t) * (8*(4*x*t)+4*x+c) := by
  dsimp only at h
  unfold T G
  field_simp at h
  linear_combination h / 64
end Field

lemma quartic_solution {c d e x : ℚ_[p]} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1)
    (hx : 1 < ‖16*x‖) : ∃ u, 1 < ‖4*u‖ ∧
      T c d u ^ 2 = G c d e u * (8*u+4*x+c) := by
  let q : ℤ_[p] := ⟨(16*x)⁻¹, by change ‖(16*x)⁻¹‖ ≤ 1; rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hx).le⟩
  let c' : ℤ_[p] := ⟨c,hc⟩
  let d' : ℤ_[p] := ⟨d,hd⟩
  let e' : ℤ_[p] := ⟨e,he⟩
  have hq : ‖q‖ < 1 := by
    change ‖(16*x)⁻¹‖ < 1
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  obtain ⟨t,ht,ht'⟩ := quartic_hensel q (c'+16*d'*q) (8*d'*q+128*e'*q^2)
    (64*(c'*e'-d'^2)*q^3+16*e'*q^2) hq
  refine ⟨4*x*(t : ℚ_[p]), ?_, quartic_identity hx0 ?_⟩
  · rw [show 4*(4*x*(t : ℚ_[p])) = (16*x)*t by ring, norm_mul, PadicInt.norm_coe, ht, mul_one]
    exact hx
  · have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ht'
    push_cast at h
    exact h
end TwoMarked.LocalLift
