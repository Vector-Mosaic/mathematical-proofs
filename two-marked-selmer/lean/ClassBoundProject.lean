import ClassBoundLattice
import ClassBoundHeight
import ClassBoundPoints

/-!
# The family of norm curves for the cubic class-group bound

The nonidentity classes are partitioned by the trace-zero projection of
a small generator. There are O(R) projections, with R = D^(1/6).
The map from any one fiber to integral points on its norm curve is
injective. Counting classes thus costs a single point bound per fiber.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_h₂ (K : Type*) [Field K] [NumberField K] : 1 ≤ (h₂ K:ℝ) := by
  unfold h₂
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

lemma scale (K : Type*) [Field K] [NumberField K] :
    1 ≤ D K^(1/6:ℝ) ∧ (D K^(1/6:ℝ))^6 = D K := by
  have hd := one_le_D K
  refine ⟨Real.one_le_rpow hd (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hd)]
  norm_num

private lemma scale_expression {R d : ℝ} (hr : 1 ≤ R) (he : R^6 = d) :
    1 + (162*R^2) * d^(-1/6:ℝ) + (162*R^2)^2 * d^(-1/2:ℝ) ≤ 26407*R := by
  have hp := zero_lt_one.trans_le hr
  rw [← he, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_natCast_mul hp.le,
    show (↑(6:ℕ):ℝ) * (-1/6:ℝ) = -1 by norm_num,
    show (↑(6:ℕ):ℝ) * (-1/2:ℝ) = -(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_neg hp.le 1, Real.rpow_neg hp.le, Real.rpow_one,
    Real.rpow_natCast]
  field_simp
  nlinarith

theorem projection_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 3 →
      ∀ (R : ℝ), 1 ≤ R → R^6 = D K → ∀ (s : Finset (𝓞 K)),
        (∀ z ∈ s, Algebra.trace ℤ (𝓞 K) z = 0 ∧ ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ 162*R^2) →
        (s.card:ℝ) ≤ C * R := by
  obtain ⟨C,hC,h⟩ := trace_zero_count
  refine ⟨C*26407,by positivity,?_⟩
  intro K _ _ hK R hr he s hs
  rw [mul_assoc]
  exact (h K hK s _ (by positivity) hs).trans
    (mul_le_mul_of_nonneg_left (scale_expression hr he) hC.le)

lemma recover {x y : 𝓞 K} (h₁ : proj x = proj y) (h₂ : shift x = shift y) : x = y := by
  apply mul_left_cancel₀ (show (9:𝓞 K) ≠ 0 by norm_num)
  rw [← proj_shift,← proj_shift,h₁,h₂]

private lemma count_fiber {z : TwoClasses K → 𝓞 K} {n : TwoClasses K → ℤ}
    (hc : ∀ c, Carried c (z c)) (s : Finset (TwoClasses K)) (w : 𝓞 K)
    (hm : ∀ c ∈ s, proj (z c) = w) :
    (s.image (fun c => (shift (z c),27*n c))).card = s.card := by
  apply card_image_iff.mpr
  intro c h d k he
  have hz := recover ((hm c h).trans (hm d k).symm) (congrArg Prod.fst he)
  exact (hc c).unique (hz.symm ▸ hc d)

section
variable {F : Type} [Field F] [NumberField F]

private lemma class_count (hF : finrank ℚ F = 3) {R B : ℝ} (hR : 1 ≤ R)
    (hD : R^6 = D F)
    (hp : ∀ (A B' : ℤ), |(A:ℝ)| ≤ (20*R)^4 → |(B':ℝ)| ≤ (20*R)^6 →
      (∃ θ : F, θ^3 + (A:F)*θ + B' = 0 ∧ Algebra.adjoin ℚ ({θ}:Set F) = ⊤) →
      ∀ s : Finset (ℤ × ℤ),
        (∀ z ∈ s, z.2^2 = z.1^3+A*z.1+B' ∧ |(z.1:ℝ)| ≤ (20*R)^2 ∧
          |(z.2:ℝ)| ≤ (20*R)^3) → (s.card : ℝ) ≤ B)
    {C : ℝ}
    (hproj : ∀ s : Finset (𝓞 F),
        (∀ z ∈ s, Algebra.trace ℤ (𝓞 F) z = 0 ∧ ∀ φ : F →+* ℂ, ‖φ (z:F)‖ ≤ 162*R^2) →
        (s.card:ℝ) ≤ C * R) (hB : 0 ≤ B) :
    (h₂ F:ℝ) ≤ C * R * B + 1 := by
  have hr := zero_lt_one.trans_le hR
  choose z hc hz hsq using small_generator hF R hr hD
  choose n _ hn using hsq
  let p (c : TwoClasses F) := proj (z c)
  let t (c : TwoClasses F) := (shift (z c),27*n c)
  let s := (univ : Finset (TwoClasses F)).erase 1
  let W := s.image p
  have hw (w) (h : w ∈ W) : w ≠ 0 ∧ Algebra.trace ℤ (𝓞 F) w = 0 ∧
      ∀ φ : F →+* ℂ, ‖φ (w:F)‖ ≤ 162*R^2 := by
    obtain ⟨c,hc',rfl⟩ := mem_image.mp h
    exact ⟨fun he => (mem_erase.mp hc').1
      (Subtype.ext (class_one_of_zero_proj hF (hn c) he (hc c))), trace_proj hF _,
      projection_le hF (hz c)⟩
  have hW := hproj W (fun w h => (hw w h).2)
  have bound (w : 𝓞 F) (h : w ∈ W) :
      ((s.filter (fun c => p c = w)).card:ℝ) ≤ B := by
    let T := s.filter (fun c => p c = w)
    have he : (T.image t).card = T.card :=
      count_fiber hc T w (n:=n) (fun c h => (mem_filter.mp h).2)
    change (T.card:ℝ) ≤ B
    rw [← he]
    obtain ⟨hw₀,ht,hφ⟩ := hw w h
    obtain ⟨hA,hB'⟩ := model_le hF ht hφ
    apply hp (lin w) (nm w) hA hB' (primitive_root hF hw₀ ht)
    intro u hu
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hu
    rw [← (mem_filter.mp hc').2]
    exact ⟨on_curve hF _ _ (hn c), point_le hF hr.le (hz c) _ (hn c)⟩
  have hcount : (s.card:ℝ) ≤ C * R * B := by
    rw [card_eq_sum_card_fiberwise
      (show Set.MapsTo p (↑s) (↑W) from fun c h => mem_image_of_mem p h),Nat.cast_sum]
    apply (sum_le_sum bound).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hB
  have he : h₂ F = s.card + 1 := by
    rw [h₂,Nat.card_eq_fintype_card,← card_univ]
    exact (card_erase_add_one (mem_univ _)).symm
  rw [he, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left hcount 1

end


theorem feedback (h : PointsBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = 3 →
      (h₂ K:ℝ) ≤ C * D K ^ ((1+ε)/6) * (h₂ K:ℝ)^(0.4015:ℝ) := by
  obtain ⟨A,hA,ha⟩ := projection_count
  obtain ⟨B,hB,hb⟩ := h hε
  refine ⟨A*B*(20:ℝ)^ε+1,by positivity,?_⟩
  intro K _ _ hK
  let R := D K ^ (1/6:ℝ)
  obtain ⟨hr,he⟩ := scale K
  have hr' : 1 ≤ R := hr
  have hp := zero_lt_one.trans_le hr'
  have hh := one_le_h₂ K
  have hd := one_le_D K
  have hr₀ : 1 ≤ 20*R := by linarith
  have hcard := class_count hK hr' he (fun a b => hb K hK (20*R) a b hr₀)
    (ha K hK R hr' he) (by positivity)
  have he' : D K ^ ((1+ε)/6) = R * R^ε := by
    rw [show (1+ε)/6 = (1/6:ℝ)*(1+ε) by ring,Real.rpow_mul (zero_le_one.trans hd)]
    change R ^ (1+ε) = _
    rw [Real.rpow_add hp,Real.rpow_one]
  rw [he']
  rw [Real.mul_rpow (by norm_num) hp.le] at hcard
  apply hcard.trans
  have hbase : 1 ≤ R * R^ε * (h₂ K:ℝ)^(0.4015:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr'
      (Real.one_le_rpow hr' hε.le)) (Real.one_le_rpow hh (by norm_num))
  linarith only [hbase]

end TwoMarked.ClassBound

#print axioms TwoMarked.ClassBound.feedback
