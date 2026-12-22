import TransferenceConicAlgebra

/-! # Polynomial bounds on integral norm coordinates and coefficients -/

namespace TwoMarked.Incidence.Conic
variable {R a b c d e f t : ℤ}

theorem det_bound (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) :
    |a*c-b^2| ≤ 2*R^2 := by
  have hr := (abs_nonneg _).trans ha
  calc
    _ ≤ |a| * |c| + |b|^2 := by rw [← abs_mul,← abs_pow]; exact abs_sub _ _
    _ ≤ R*R + R^2 := by gcongr
    _ = _ := by ring

theorem lead_bound (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (ht : |t| ≤ 1) : |lead a b c t| ≤ 4*R := by
  have hr := (abs_nonneg _).trans ha
  unfold lead
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
  calc
    _ ≤ R + 2*R*1 + R*1^2 := by gcongr
    _ = _ := by ring

theorem critical_bound (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (hd : |d| ≤ R) (he : |e| ≤ R) (hf : |f| ≤ R) :
    |critical a b c d e f| ≤ 12 * R^3 := by
  have hr := (abs_nonneg _).trans ha
  have hi := det_bound ha hb hc
  unfold critical
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (by decide : (0:ℤ) ≤ 4),
    abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
  calc
    _ ≤ 4*(2*R^2)*R + R*R^2 + 2*R*R*R + R*R^2 := by gcongr
    _ = _ := by ring

theorem linear_bound (ha : |a| ≤ R) (hb : |b| ≤ R) (ht : |t| ≤ 1) :
    |a+b*t| ≤ 2*R := by
  have hr := (abs_nonneg _).trans ha
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  calc
    _ ≤ R + R*1 := by gcongr
    _ = _ := by ring

theorem norm_bound (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (hd : |d| ≤ R) (he : |e| ≤ R) (hf : |f| ≤ R) (ht : |t| ≤ 1) :
    |-(lead a b c t) * critical a b c d e f| ≤ 48*R^4 := by
  rw [abs_mul,abs_neg]
  have hr := (abs_nonneg _).trans ha
  apply (mul_le_mul (lead_bound ha hb hc ht) (critical_bound ha hb hc hd he hf)
    (abs_nonneg _) (by positivity)).trans_eq
  ring

theorem encode_bound {x : ℤ × ℤ} (hr : 1 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R)
    (hd : |d| ≤ R) (he : |e| ≤ R) (ht : |t| ≤ 1)
    (hx : |x.1| ≤ R) (hy : |x.2| ≤ R) :
    |(encode a b c d e t x).1| ≤ 48*R^4 ∧ |(encode a b c d e t x).2| ≤ 48*R^4 := by
  have hi := det_bound ha hb hc
  have hl := lead_bound ha hb hc ht
  have hj := linear_bound hb hc ht
  have hk := linear_bound hd he ht
  have hs : |shift t x| ≤ 2 * R := by
    rw [shift,mul_comm t,sub_eq_add_neg, ← mul_neg]
    exact linear_bound hy hx (by rwa [abs_neg])
  have hr₁ := pow_le_pow_right₀ hr (by decide : 1 ≤ (4:ℕ))
  rw [pow_one] at hr₁
  have hr₂ := pow_le_pow_right₀ hr (by decide : 2 ≤ (4:ℕ))
  have hr₃ := pow_le_pow_right₀ hr (by decide : 3 ≤ (4:ℕ))
  simp only [encode]
  constructor
  · apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    calc
      _ ≤ 2*(2*R^2)*(2*R) + (4*R)*R + (2*R)*(2*R) := by gcongr
      _ ≤ _ := by linarith
  · apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    calc
      _ ≤ 2*(4*R)*R + 2*(2*R)*(2*R) + 2*R := by gcongr
      _ ≤ _ := by linarith

/-- The norm estimate used by this reduction. It is uniform in
both the quadratic coefficient and the represented integer. -/
def NormCount : Prop := ∀ {ε : ℝ}, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ D N : ℤ, D ≠ 0 → N ≠ 0 →
    |(D:ℝ)| ≤ R → |(N:ℝ)| ≤ R → ∀ S : Finset (ℤ × ℤ),
      (∀ x ∈ S, |(x.1:ℝ)| ≤ R ∧ |(x.2:ℝ)| ≤ R ∧ x.1^2-D*x.2^2=N) →
        (S.card:ℝ) ≤ C*R^ε

theorem count_of_pell (hpell : NormCount) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ a b c d e f : ℤ,
      |a| ≤ (R:ℤ) → |b| ≤ (R:ℤ) → |c| ≤ (R:ℤ) → |d| ≤ (R:ℤ) →
      |e| ≤ (R:ℤ) → |f| ≤ (R:ℤ) → a*c-b^2 ≠ 0 →
      4*(a*c-b^2)*f-c*d^2+2*b*d*e-a*e^2 ≠ 0 →
      ∀ S : Finset (ℤ × ℤ), (∀ x ∈ S, |x.1| ≤ (R:ℤ) ∧ |x.2| ≤ (R:ℤ) ∧
        a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f=0) →
        (S.card:ℝ) ≤ C*(R:ℝ)^ε := by
  obtain ⟨K,hK,hk⟩ := hpell (show 0 < ε/4 by positivity)
  refine ⟨K * 48^(ε/4),by positivity,?_⟩
  intro R hR a b c d e f ha hb hc hd he hf hn hcrit S hs
  obtain ⟨t,ht,hl⟩ := pivot a b c hn
  have hr : (1:ℤ) ≤ R := by exact_mod_cast hR
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : (1:ℝ) ≤ 48*(R:ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR')
  have hD : |(-(a*c-b^2):ℤ)| ≤ 48*(R:ℤ)^4 := by
    rw [abs_neg]
    exact (det_bound ha hb hc).trans (by
      linarith [pow_le_pow_right₀ hr (by decide : 2 ≤ (4:ℕ)),one_le_pow₀ (n:=4) hr])
  have hN := norm_bound ha hb hc hd he hf ht
  have hco : critical a b c d e f ≠ 0 := hcrit
  have hc' := hk _ h₁ _ _ (neg_ne_zero.mpr hn) (mul_ne_zero (neg_ne_zero.mpr hl) hco)
    (by exact_mod_cast hD) (by exact_mod_cast hN) (S.image (encode a b c d e t)) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hx,hy,h⟩ := hs _ hy
      obtain ⟨h₃,h₄⟩ := encode_bound hr ha hb hc hd he ht hx hy
      exact ⟨by exact_mod_cast h₃,by exact_mod_cast h₄,norm_equation h⟩)
  rw [Finset.card_image_of_injective _ (encode_inj d e hn hl)] at hc'
  apply hc'.trans_eq
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (↑(4:ℕ):ℝ) * (ε/4) = ε by push_cast; ring, mul_assoc]

end TwoMarked.Incidence.Conic

#print axioms TwoMarked.Incidence.Conic.count_of_pell
