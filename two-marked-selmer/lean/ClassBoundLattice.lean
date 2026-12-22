import ClassBoundDet

/-!
# Counting short cubic generators

Take a shortest difference w of two points in the set. The signed integer
determinant of (1,w,z) divides the set into fibers. Two points of one
fiber differ by q w, where q is rational and either zero or of absolute
value at least one. Counting those q in unit intervals gives the
rank-two estimate without constructing a reduced basis or fundamental
domain. The argument works in both signatures.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]

lemma house_le_of_embeddings {z : K} {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ φ : K →+* ℂ, ‖φ z‖ ≤ X) : house z ≤ X := by
  exact (pi_norm_le_iff_of_nonneg hX).mpr h

lemma house_smul_rat (q : ℚ) (z : K) : house (q • z) = |(q:ℝ)| * house z := by
  have h (u : K) : ∃ φ : K →+* ℂ, house u = ‖φ u‖ := by
    rw [house_eq_sup']
    obtain ⟨φ,_,hφ⟩ := exists_mem_eq_sup' univ_nonempty
      (fun ψ : K →+* ℂ => ‖ψ u‖₊)
    exact ⟨φ,by rw [hφ,coe_nnNorm]⟩
  have g (φ : K →+* ℂ) : ‖φ (q • z)‖ = |(q:ℝ)| * ‖φ z‖ := by
    rw [Rat.smul_def, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
  apply le_antisymm
  · obtain ⟨φ,hφ⟩ := h (q • z)
    rw [hφ,g]
    exact mul_le_mul_of_nonneg_left (norm_embedding_le_house _ φ) (abs_nonneg _)
  obtain ⟨φ,hφ⟩ := h z
  rw [hφ,← g]
  exact norm_embedding_le_house _ _

lemma house_sub_le (x y : K) : house (x-y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private lemma box_card (X : ℝ) (hx : 0 ≤ X) :
    ((Icc (-⌈X⌉) ⌈X⌉).card:ℝ) ≤ 2*X + 3 := by
  have hc : 0 ≤ ⌈X⌉ := Int.ceil_nonneg hx
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.ceil_lt_add_one X]

private lemma mem_box {x : ℤ} {X : ℝ} (h : |(x:ℝ)| ≤ X) : x ∈ Icc (-⌈X⌉) ⌈X⌉ := by
  have hg := abs_le.mp (h.trans (Int.le_ceil X))
  exact mem_Icc.mpr (by exact_mod_cast hg)

private lemma count_line {s : Finset (𝓞 K)} {w : 𝓞 K} {X : ℝ} (hX : 0 ≤ X)
    (hp : 0 < house (w:K))
    (ht : ∀ z ∈ s, house (z:K) ≤ X)
    (hmin : ∀ z ∈ s, ∀ y ∈ s, z ≠ y → house (w:K) ≤ house ((z:K)-y))
    (hline : ∀ z ∈ s, ∀ y ∈ s, ∃ q : ℚ, (z:K) - y = q • (w:K)) :
    (s.card:ℝ) ≤ 4*X / house (w:K) + 5 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  choose! q hq using fun z hz => hline z hz a ha
  have hb (z) (hz : z ∈ s) : |(q z : ℝ)| ≤ 2*X / house (w:K) := by
    rw [le_div_iff₀ hp, ← house_smul_rat, ← hq z hz]
    exact (house_sub_le _ _).trans (by linarith [ht z hz,ht a ha])
  let Y := 2*X / house (w:K) + 1
  have hm : Set.MapsTo (fun z => ⌊(q z : ℝ)⌋) (s : Set (𝓞 K)) (↑(Icc (-⌈Y⌉) ⌈Y⌉)) := by
    intro z hz
    apply mem_box
    apply abs_le.mpr
    have hl := (abs_le.mp (hb z hz)).1
    have hu := (abs_le.mp (hb z hz)).2
    unfold Y
    constructor
    · linarith [Int.lt_floor_add_one (q z : ℝ)]
    · linarith [Int.floor_le (q z : ℝ)]
  have hi : Set.InjOn (fun z => ⌊(q z : ℝ)⌋) (s : Set (𝓞 K)) := by
    intro z hz y hy h
    by_contra hne
    have hm := hmin z hz y hy hne
    have he : (z:K)-y = (q z-q y) • (w:K) := by
      rw [sub_smul,← hq _ hz,← hq _ hy,sub_sub_sub_cancel_right]
    rw [he,house_smul_rat,Rat.cast_sub] at hm
    have hsep : 1 ≤ |(q z:ℝ)-q y| :=
      le_of_mul_le_mul_right (by simpa using hm) hp
    change ⌊(q z:ℝ)⌋ = ⌊(q y:ℝ)⌋ at h
    have hne' : |(q z:ℝ)-q y| < 1 := by
      have hf := congrArg (fun a : ℤ => (a:ℝ)) h
      apply abs_lt.mpr
      constructor <;> linarith [Int.floor_le (q z:ℝ),Int.floor_le (q y:ℝ),
        Int.lt_floor_add_one (q z:ℝ), Int.lt_floor_add_one (q y:ℝ)]
    exact hne'.not_ge hsep
  apply (Nat.cast_le (α:=ℝ)).mpr (card_le_card_of_injOn _ hm hi) |>.trans
  apply (box_card Y (by unfold Y; positivity)).trans
  unfold Y
  exact le_of_eq (by ring)


private lemma count_fibers (hK : finrank ℚ K = 3) {s : Finset (𝓞 K)} {w : 𝓞 K}
    (hw : w ≠ 0) (ht : Algebra.trace ℤ (𝓞 K) w = 0)
    {X : ℝ} (hX : 0 ≤ X) (hp : 0 < house (w:K))
    (hs : ∀ z ∈ s, Algebra.trace ℤ (𝓞 K) z = 0 ∧ house (z:K) ≤ X)
    (hmin : ∀ z ∈ s, ∀ y ∈ s, z ≠ y → house (w:K) ≤ house ((z:K)-y)) :
    (s.card:ℝ) ≤ (12 * house (w:K) * X / Real.sqrt (D K) + 3) *
      (4 * X / house (w:K) + 5) := by
  have hd : 0 < Real.sqrt (D K) := Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_D _))
  let B := 6 * house (w:K) * X / Real.sqrt (D K)
  let T := Icc (-⌈B⌉) ⌈B⌉
  have hm : Set.MapsTo (idx hK w) (↑s) (↑T) := by
    intro z hz
    apply mem_box
    apply (le_div_iff₀ hd).mpr
    exact (idx_bound hK w z).trans (mul_le_mul_of_nonneg_left (hs z hz).2 (by positivity))
  have hc : (T.card:ℝ) ≤ 12 * house (w:K) * X / Real.sqrt (D K) + 3 :=
      (box_card B (by unfold B; positivity)).trans (by unfold B; exact le_of_eq (by ring))
  have hf (i : ℤ) : ((s.filter (fun z => idx hK w z = i)).card:ℝ) ≤
      4 * X / house (w:K) + 5 := by
    apply count_line hX hp
    · exact fun z hz => (hs z (mem_filter.mp hz).1).2
    · exact fun z hz y hy => hmin z (mem_filter.mp hz).1 y (mem_filter.mp hy).1
    intro z hz y hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact idx_line hK hw ht (hs z hz).1 (hs y hy).1 (hz'.trans hy'.symm)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ T, (4 * X / house (w:K) + 5) := sum_le_sum (fun i _ => hf i)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)


lemma sixth_root {d : ℝ} (hd : 0 ≤ d) :
    (d^(1 / 6 : ℝ))^3 = Real.sqrt d := by
  rw [← Real.rpow_mul_natCast hd, Real.sqrt_eq_rpow]
  norm_num

private lemma combine {d X L : ℝ} (hd : 0 < d) (hX : 0 ≤ X)
    (hp : 0 < L) (hl : Real.sqrt d ≤ 6 * L^3) (hu : L ≤ 2*X) :
    (12 * L * X / Real.sqrt d + 3) * (4 * X / L + 5) ≤
    168 * (1 + X * d^(-1/6:ℝ) + X^2 * d^(-1/2:ℝ)) := by
  let R := d^(1/6:ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hm : R ≤ 6*L := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    unfold R
    rw [sixth_root hd.le]
    nlinarith [pow_pos hp 3]
  rw [neg_div,neg_div,Real.rpow_neg hd.le,Real.rpow_neg hd.le,← Real.sqrt_eq_rpow]
  have hq := Real.sqrt_pos.mpr hd
  have h₁ : 60 * L * X / Real.sqrt d ≤ 120 * X^2 / Real.sqrt d := by
    apply div_le_div_of_nonneg_right _ hq.le
    nlinarith
  have h₂ : 12 * X / L ≤ 72 * X * R⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hp hr]
    nlinarith
  change _ ≤ 168 * (1 + X * R⁻¹ + X^2 * (Real.sqrt d)⁻¹)
  calc
    _ = 48 * X^2 / Real.sqrt d + 60 * L * X / Real.sqrt d + 12 * X / L + 15 := by
      field_simp
      ring
    _ ≤ 48 * X^2 / Real.sqrt d + 120 * X^2 / Real.sqrt d + 72 * X * R⁻¹ + 15 :=
      add_le_add_left (add_le_add (add_le_add le_rfl h₁) h₂) _
    _ ≤ _ := by simp only [div_eq_mul_inv]; nlinarith [mul_nonneg hX (inv_nonneg.mpr hr.le)]


private lemma shortest_pair {α : Type*} (s : Finset α) (hs : 1 < s.card)
    (f : α → α → ℝ) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
      ∀ z ∈ s, ∀ y ∈ s, z ≠ y → f a b ≤ f z y := by
  let pairs := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have hpair : pairs.Nonempty := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ :=
    exists_min_image pairs (fun p => f p.1 p.2) hpair
  obtain ⟨hp,hn⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  exact ⟨a,ha,b,hb,hn,fun z hz y hy hne =>
    hmin (z,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,hne⟩)⟩

private lemma trace_count_of_difference (hK : finrank ℚ K = 3) (s : Finset (𝓞 K)) (X : ℝ)
    (hX : 0 ≤ X) (h : ∀ z ∈ s, Algebra.trace ℤ (𝓞 K) z = 0 ∧ house (z:K) ≤ X)
    (w : 𝓞 K) (hw : w ≠ 0) (hw₂ : Algebra.trace ℤ (𝓞 K) w = 0)
    (hu : house (w:K) ≤ 2*X)
    (hmin : ∀ z ∈ s, ∀ y ∈ s, z ≠ y → house (w:K) ≤ house ((z:K)-y)) :
    (s.card:ℝ) ≤ 168 * (1 + X * D K ^ (-1/6:ℝ) + X^2 * D K ^ (-1/2:ℝ)) := by
  have hd := zero_lt_one.trans_le (one_le_D K)
  have hw' : (w:K) ≠ 0 := Subtype.coe_ne_coe.mpr hw
  have hl := house_lower hK hw hw₂
  have hpos : 0 < house (w:K) :=
    zero_lt_one.trans_le (one_le_house_of_isIntegral (α := (w:K)) w.property hw')
  exact (count_fibers hK hw hw₂ hX hpos h hmin).trans (combine hd hX hpos hl hu)

theorem trace_zero_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 3 →
      ∀ (s : Finset (𝓞 K)) (X : ℝ), 0 ≤ X →
        (∀ z ∈ s, Algebra.trace ℤ (𝓞 K) z = 0 ∧ ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ X) →
        (s.card:ℝ) ≤ C * (1 + X * D K ^ (-1/6:ℝ) + X^2 * D K ^ (-1/2:ℝ)) := by
  refine ⟨168, by norm_num, ?_⟩
  intro K _ _ hK s X hX hs
  have hd := zero_lt_one.trans_le (one_le_D K)
  have h (z) (hz : z ∈ s) :
      Algebra.trace ℤ (𝓞 K) z = 0 ∧ house (z:K) ≤ X :=
    ⟨(hs z hz).1,house_le_of_embeddings hX (hs z hz).2⟩
  by_cases hcard : s.card ≤ 1
  · have he : (s.card:ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith [show 0 ≤ X * D K ^ (-1/6:ℝ) by positivity,
      show 0 ≤ X^2 * D K ^ (-1/2:ℝ) by positivity]
  obtain ⟨a,ha,b,hb,hn,hmin⟩ :=
    shortest_pair s (not_le.mp hcard) (fun z y => house ((z:K) - y))
  have he : ((a-b : 𝓞 K):K) = (a:K)-b := map_sub (algebraMap (𝓞 K) K) a b
  apply trace_count_of_difference hK s X hX h (a-b) (sub_ne_zero.mpr hn)
  · rw [map_sub,(h a ha).1,(h b hb).1,sub_zero]
  · rw [he,two_mul]
    exact (house_sub_le _ _).trans (add_le_add (h a ha).2 (h b hb).2)
  rw [he]
  exact hmin

end TwoMarked.ClassBound

#print axioms TwoMarked.ClassBound.trace_zero_count
