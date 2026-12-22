import CodeRateBasic

/-!
# A test vector for the normalized Gegenbauer recurrence

In a fixed-width interval of degrees ending at ⌊v n⌋, the forward and
backward coefficients tend uniformly to (1+v)/(1+2v) and v/(1+2v).
A geometric change of scale balances them. A quadratic tent then gives a
positive subeigenvector whose eigenvalue can be made arbitrarily close to
twice the geometric mean. The block width is fixed before taking n large.
-/

noncomputable section
namespace TwoMarked.CodeRate

open Filter Real Topology

lemma coeff_pos {n : ℕ} (hn : 3 ≤ n) (i : ℕ) : 0 < (n:ℝ)-2+2*(i:ℝ) := by
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith [(Nat.cast_nonneg (α := ℝ) i)]

theorem b_mono {n : ℕ} (hn : 3 ≤ n) : Monotone (b n) := by
  intro i j hij
  apply (div_le_div_iff₀ (coeff_pos hn i) (coeff_pos hn j)).mpr
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

theorem a_plus_b {n : ℕ} (hn : 3 ≤ n) (i : ℕ) : a n i + b n i = 1 := by
  unfold a b
  rw [← add_div, div_eq_iff (coeff_pos hn i).ne']
  ring

theorem a_anti {n : ℕ} (hn : 3 ≤ n) : Antitone (a n) := by
  intro i j hij
  linarith [b_mono hn hij, a_plus_b hn i, a_plus_b hn j]

lemma b_limit {v : ℝ} (hv : 0 < v) (m : ℕ) :
    Tendsto (fun n : ℕ => b n (⌊v * n⌋₊ - m)) atTop (𝓝 (v/(1+2*v))) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfloor : Tendsto (fun n : ℕ => ⌊v * n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hcast.const_mul_atTop hv)
  have hlim : Tendsto (fun n : ℕ => (⌊v * n⌋₊ : ℝ) / n) atTop (𝓝 v) :=
    (tendsto_nat_floor_mul_div_atTop hv.le).comp hcast
  have hj : Tendsto (fun n : ℕ => ((⌊v * n⌋₊ - m : ℕ) : ℝ) / n) atTop (𝓝 v) := by
    have H := hlim.sub (hcast.const_div_atTop (m:ℝ))
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [hfloor.eventually (eventually_ge_atTop m)] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub (hcast.const_div_atTop 2)).add
    (hj.const_mul 2)
  rw [sub_zero] at hd
  apply (hj.div hd (by positivity)).congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [Pi.div_apply, b]
  rw [← mul_div_assoc, ← div_self hn'.ne', ← sub_div, ← add_div, div_div_div_cancel_right₀ hn'.ne']


lemma choose_parameters {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (he : 0 < ε) :
    ∃ v r t : ℝ, 0 < v ∧ entropy v < rate c + ε ∧ 0 < r ∧ c < 2*t ∧
      t*r < 1 - v/(1+2*v) ∧ t < r * (v/(1+2*v)) := by
  have hθ := threshold_pos hc hc1
  have hed : ∀ᶠ x in 𝓝[>] (threshold c), entropy x < rate c + ε :=
    ((entropy_continuousAt hθ).continuousWithinAt.tendsto.eventually_lt_const
      (show entropy (threshold c) < rate c + ε from lt_add_of_pos_right _ he))
  obtain ⟨v, hvb, hv'⟩ := (hed.and (show ∀ᶠ x in 𝓝[>] (threshold c), threshold c < x from
    self_mem_nhdsWithin)).exists
  have hv := hθ.trans hv'
  let B := v/(1+2*v)
  have hB : 0 < B := by unfold B; positivity
  have hs : 0 < 1-c^2 := by nlinarith
  have hs₁ : 1 < (1+2*v)*√(1-c^2) := by
    apply (div_lt_iff₀ (by positivity)).mp
    unfold threshold at hv'
    linarith
  have hs₂ : 1 < ((1+2*v)*√(1-c^2))^2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt hs.le] at hs₂
  have hB₂ : c^2/4 < (1-B)*B := by
    dsimp [B]
    field_simp
    nlinarith only [hs₂]
  let u := √((1-B)*B)
  have hu : c/2 < u := (Real.lt_sqrt (by positivity)).mpr (by linarith)
  have hu' : 0 < u := by linarith
  have hu₂ : u^2 = (1-B)*B := Real.sq_sqrt (by linarith [sq_nonneg c])
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hu
  refine ⟨v, u/B,t,hv,hvb,by positivity,by linarith,?_,?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hB]
    change t*u < (1-B)*B
    nlinarith
  · change t < u/B*B
    rwa [div_mul_cancel₀ _ hB.ne']

lemma choose_block {c t : ℝ} (hc : 0 < c) (ht : c < 2*t) :
    ∃ (m : ℕ) (η : ℝ), 2 ≤ m ∧ 0 < η ∧ c+η < 2*t ∧
    2*t ≤ (2*t-(c+η)) * ((m:ℝ)-1) := by
  obtain ⟨z,hz,hz'⟩ := exists_between ht
  obtain ⟨m,hm⟩ := exists_nat_gt (2*t/(2*t-z) + 2)
  have hd : 0 < 2*t-z := by linarith
  have hn : 0 < 2*t := hc.trans ht
  have h₂ : (2:ℝ) ≤ m := by linarith [div_pos hn hd]
  refine ⟨m,z-c,by exact_mod_cast h₂, by linarith, by linarith, ?_⟩
  rw [show c + (z-c) = z by ring, mul_comm (2*t-z)]
  apply (div_le_iff₀ hd).mp
  linarith


/-- Degree support is the *interior* of [k-m,k]. -/
def window (m k j : ℕ) : ℝ :=
  ((j:ℝ) - ((k:ℝ)-m))*((k:ℝ)-j)

def weight (r : ℝ) (m k j : ℕ) : ℝ := r^j * max 0 (window m k j)

lemma weight_nonneg {r : ℝ} (hr : 0 < r) (m k j : ℕ) : 0 ≤ weight r m k j := by
  unfold weight
  positivity

lemma weight_zero_left {m k j : ℕ} (r : ℝ) (h : j+m ≤ k) :
    weight r m k j = 0 := by
  have h' : (j:ℝ) + m ≤ k := by exact_mod_cast h
  have h₁ : (j:ℝ)-((k:ℝ)-m) ≤ 0 := by linarith
  have h₂ : 0 ≤ (k:ℝ)-j := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  unfold weight window
  rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg h₁ h₂), mul_zero]

lemma weight_zero_right {m k j : ℕ} (r : ℝ) (h : k ≤ j) :
    weight r m k j = 0 := by
  have h' : (k:ℝ) ≤ j := by exact_mod_cast h
  have h₁ : 0 ≤ (j:ℝ)-((k:ℝ)-m) := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have h₂ : (k:ℝ)-j ≤ 0 := by linarith
  unfold weight window
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos h₁ h₂), mul_zero]

lemma weight_sum_pos {m k : ℕ} {r : ℝ} (hr : 0 < r) (hm : 2 ≤ m) (hk : m ≤ k) :
    0 < ∑ j ∈ Finset.range (k+1), weight r m k j := by
  refine Finset.sum_pos' (fun j _ => weight_nonneg hr m k j)
    ⟨k-1, Finset.mem_range.mpr (by omega), ?_⟩
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hwin : 0 < window m k (k-1) := by
    unfold window
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    exact mul_pos (by linarith) (by linarith)
  exact mul_pos (pow_pos hr _) (lt_of_lt_of_le hwin (le_max_right _ _))

lemma window_lower {m k j : ℕ} (h₁ : k < j+m) (h₂ : j < k) :
    (m:ℝ)-1 ≤ window m k j := by
  have h₃ : (k:ℝ) + 1 ≤ j+m := by exact_mod_cast h₁
  have h₄ : (j:ℝ) + 1 ≤ k := by exact_mod_cast h₂
  unfold window
  nlinarith only [mul_nonneg (show 0 ≤ (j:ℝ)-((k:ℝ)-m)-1 by linarith)
    (show 0 ≤ (k:ℝ)-j-1 by linarith)]

lemma window_recurrence {m k j : ℕ} {c t η : ℝ} (ht' : c+η < 2*t)
    (hm : 2*t ≤ (2*t-(c+η)) * ((m:ℝ)-1)) (hj : 1 ≤ j)
    (hw : (m:ℝ)-1 ≤ window m k j) :
    (c+η) * window m k j ≤ t * window m k (j-1) + t * window m k (j+1) := by
  have hid : window m k (j-1) + window m k (j+1) = 2 * window m k j - 2 := by
    unfold window
    rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring
  rw [← mul_add, hid]
  nlinarith only [hm, mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht'.le)]


theorem weight_recurrence {n k m : ℕ} {r t c η : ℝ} (hr : 0 < r)
    (ht : 0 < t) (ht' : c+η < 2*t) (hm : 2*t ≤ (2*t-(c+η)) * ((m:ℝ)-1))
    (hn : 3 ≤ n) (hm' : 2 ≤ m) (hk : m ≤ k)
    (hA : t*r ≤ a n k) (hB : t ≤ r * b n (k-m)) (j : ℕ) :
    (c+η)*weight r m k j ≤ a n (j-1)*weight r m k (j-1)
      + b n (j+1)*weight r m k (j+1) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ a n (j-1) := div_nonneg
    (by linarith [(Nat.cast_nonneg (α := ℝ) (j-1))]) (coeff_pos hn _).le
  have hb : 0 ≤ b n (j+1) := div_nonneg (by positivity) (coeff_pos hn _).le
  have hout : weight r m k j = 0 → (c+η)*weight r m k j ≤
      a n (j-1)*weight r m k (j-1) + b n (j+1)*weight r m k (j+1) := by
    intro hz
    rw [hz,mul_zero]
    exact add_nonneg (mul_nonneg ha (weight_nonneg hr _ _ _))
      (mul_nonneg hb (weight_nonneg hr _ _ _))
  by_cases h₁ : j+m ≤ k
  · exact hout (weight_zero_left r h₁)
  by_cases h₂ : k ≤ j
  · exact hout (weight_zero_right r h₂)
  have hj : 1 ≤ j := by omega
  have hw := window_lower (lt_of_not_ge h₁) (lt_of_not_ge h₂)
  have hw' : 0 ≤ window m k j := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm'
    linarith
  have g (i : ℕ) (u : ℝ) (h : r^j*t ≤ u*r^i) :
      r^j * (t * window m k i) ≤ u * weight r m k i := by
    unfold weight
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right h (le_max_left _ _))
  have hleft : r^j*t ≤ a n (j-1)*r^(j-1) := by
    calc
      _ = t*r*r^(j-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA.trans (a_anti hn (by omega))) (by positivity)
  have hright : r^j*t ≤ b n (j+1)*r^(j+1) := by
    have h := hB.trans (mul_le_mul_of_nonneg_left (b_mono hn (show k-m ≤ j+1 by omega)) hr.le)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hr.le j)).trans_eq (by ring)
  calc
    _ = r^j * ((c+η) * window m k j) := by
      rw [weight, max_eq_right hw']
      ring
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (window_recurrence ht' hm hj hw)
        (pow_nonneg hr.le j))
      rw [mul_add]
      exact add_le_add (g _ _ hleft) (g _ _ hright)


/-- A family of finitely supported weights which beats the target cosine
by a fixed amount, and whose dimension cost is at the exact entropy rate
up to any prescribed positive error. -/
theorem eventually_weights {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (w : ℕ → ℝ),
      0 < k ∧ w 0 = 0 ∧ (∀ j, 0 ≤ w j) ∧ (∀ j, k < j → w j = 0) ∧
      (0 < ∑ j ∈ Finset.range (k+1), w j) ∧
      (∀ j, (c+η)*w j ≤ a n (j-1)*w (j-1) + b n (j+1)*w (j+1)) ∧
      ((n+k).choose k : ℝ) ≤ exp ((rate c + ε)*n) := by
  obtain ⟨v,r,t,hv,hve,hr,ht,hA,hB⟩ := choose_parameters hc hc1 he
  obtain ⟨m,η,hm,hη,hct,hw⟩ := choose_block hc ht
  have hK : Tendsto (fun n : ℕ => ⌊v*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
  have h₁ : ∀ᶠ n : ℕ in atTop, b n ⌊v*n⌋₊ < 1-t*r := by
    simpa using (b_limit hv 0).eventually_lt_const
      (show v/(1+2*v) < 1-t*r by linarith)
  have h₂ := ((b_limit hv m).const_mul r).eventually_const_lt hB
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop 3, hK.eventually (eventually_ge_atTop m), h₁, h₂]
    with n hn hk ha hb
  let k := ⌊v*n⌋₊
  change m ≤ k at hk
  change b n k < 1-t*r at ha
  have ha' : t*r ≤ a n k := by linarith [a_plus_b hn k]
  refine ⟨k, weight r m k, by omega, weight_zero_left r (by omega),
    weight_nonneg hr m k, fun _ h => weight_zero_right r h.le,
    weight_sum_pos hr hm hk, weight_recurrence hr (by linarith) hct hw hn hm hk ha' hb.le, ?_⟩
  have hk' : (k:ℝ) ≤ v*n := Nat.floor_le (by positivity)
  exact (choose_le_entropy hv hk').trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hve.le (by positivity)))


/-- The finite positive-kernel inequality for a code of size M. -/
def FiniteBound (n : ℕ) (c M : ℝ) : Prop :=
  ∀ (η : ℝ) (k : ℕ) (w : ℕ → ℝ),
    0 < η → 0 < k → w 0 = 0 → (∀ j, 0 ≤ w j) → (∀ j, k < j → w j = 0) →
    (0 < ∑ j ∈ Finset.range (k+1), w j) →
    (∀ j, (c+η)*w j ≤ a n (j-1)*w (j-1) + b n (j+1)*w (j+1)) →
    η*M ≤ ((n+k).choose k : ℝ)

/-- Uniform in all codes at dimension n. The constant reciprocal spectral
gain is absorbed in a second half of the prescribed error. -/
theorem eventually_bound {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, FiniteBound n c M → M ≤ exp ((rate c + ε)*n) := by
  obtain ⟨η,hη,hw⟩ := eventually_weights hc hc1 (half_pos he)
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg := (tendsto_exp_atTop.comp (hcast.const_mul_atTop (half_pos he))).eventually
    (eventually_ge_atTop (1/η))
  filter_upwards [hw,hg] with n hn hgain
  obtain ⟨k,w,hk,h₀,hw',hz,hs,hr,hb⟩ := hn
  intro M hM
  change 1/η ≤ exp (ε/2*n) at hgain
  have h₁ := (hM η k w hη hk h₀ hw' hz hs hr).trans hb
  calc
    M = (1/η) * (η*M) := by field_simp
    _ ≤ (1/η) * exp ((rate c + ε/2)*n) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ exp (ε/2*n) * exp ((rate c + ε/2)*n) :=
      mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- A slightly increased admissible cosine still gives the prescribed
rate. The increase is fixed before n varies. -/
theorem eventually_bound_slack {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (he : 0 < ε) :
    ∃ s : ℝ, c < s ∧ s < 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ M : ℝ, FiniteBound n s M → M ≤ exp ((rate c + ε)*n) := by
  have hlim : ∀ᶠ x in 𝓝[>] c, rate x < rate c + ε :=
    (rate_continuousAt hc hc1).continuousWithinAt.tendsto.eventually_lt_const
      (lt_add_of_pos_right _ he)
  have h₁ : ∀ᶠ x in 𝓝[>] c, x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc1)
  obtain ⟨s,hs,hs₁,hcs⟩ := (hlim.and (h₁.and
    (show ∀ᶠ x in 𝓝[>] c, c < x from self_mem_nhdsWithin))).exists
  refine ⟨s,hcs,hs₁,?_⟩
  simpa only [add_sub_cancel] using
    eventually_bound (hc.trans hcs) hs₁ (sub_pos.mpr hs)

#print axioms eventually_bound_slack

end TwoMarked.CodeRate
