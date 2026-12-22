import Target
import Ranges

/-!
# Passing a weighted estimate from witnessed cylinders to all labels

At every fixed modulus the weight of a union, with the full denominator,
tends to twenty-eight times its density. We use this to control the
complement of a finite union of witnessed cylinders. No uniform error in
this auxiliary modulus is needed.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust Comparison

theorem weight_nonneg (x : Label) : 0 ≤ Moving.weight x := by
  unfold Moving.weight
  positivity

theorem frequency {m : ℕ} [NeZero m] (U : Finset (Quad m)) :
    Tendsto (fun N => ((below (cut U) N).card:ℝ) / (allLabels N).card)
      atTop (𝓝 (density U)) := by
  simp_rw [filter_cut]
  exact Frequency.tendsto_union m U

theorem fixed_size (h : ExactAverage) {m : ℕ} [NeZero m] (U : Finset (Quad m)) :
    Tendsto (mass size U) atTop (𝓝 (12 * density U)) :=
  mass_finite _ _ (fun u _ => h.2.2 m {u} (singleton_nonempty u))

theorem fixed_weight (h : ExactAverage) {m : ℕ} [NeZero m] (U : Finset (Quad m)) :
    Tendsto (mass Moving.weight U) atTop (𝓝 (28 * density U)) := by
  have ht := ((frequency U).const_mul 16).add (fixed_size h U)
  rw [show 16 * density U + 12 * density U = 28 * density U by ring] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  simp only [mass, Moving.weight, size, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_div_assoc, ← add_div, mul_comm (16:ℝ)]

theorem dense_witnesses {b : ℝ} (hb : 0 < b) :
    ∃ (m : ℕ) (_ : NeZero m) (G : Finset (Quad m)),
      (∀ u ∈ G, Witnessed u) ∧ 28 * density Gᶜ < b := by
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (31/32:ℝ)) (by norm_num) (by norm_num)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5/6:ℝ)) (by norm_num)
        (by norm_num))).const_mul 28
  rw [add_zero,mul_zero] at hz
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hz).2 b hb).exists
  obtain ⟨m,hm,G,hg,_,hlt⟩ := coverage testA testB 100 testA_card testB_card n
  refine ⟨m,hm,G,hg,?_⟩
  rw [density_compl]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlt (by norm_num)) hn

variable {α : Type*} {l : Filter α} {j : α → ℕ} {f : α → Label → ℝ}

theorem finite_vanish (hj : Tendsto j l atTop) {m : ℕ} [NeZero m]
    (G : Finset (Quad m))
    (he : ∀ u ∈ G, Tendsto (fun a => avg (unitFamily u (j a)) (f a)) l (𝓝 0)) :
    Tendsto (fun a => mass (f a) G (j a)) l (𝓝 0) := by
  have h : ∀ u ∈ G, Tendsto (fun a => mass (f a) {u} (j a)) l (𝓝 0) := by
    intro u hu
    have hm := ((frequency {u}).comp hj).mul (he u hu)
    rw [mul_zero] at hm
    exact hm.congr' (Eventually.of_forall fun a =>
      mul_avg_card (unitFamily u (j a)) (f a) (allLabels (j a)).card)
  have hs := tendsto_finsetSum G h
  rw [sum_const_zero] at hs
  exact hs.congr' (Eventually.of_forall fun a => (mass_sum (f a) G (j a)).symm)

/-- The cutoff may vary independently of the height. -/
theorem full_from_witnessed (h : ExactAverage) (hj : Tendsto j l atTop)
    (hb : ∀ a x, 0 ≤ f a x ∧ f a x ≤ Moving.weight x)
    (he : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u →
      Tendsto (fun a => avg (unitFamily u (j a)) (f a)) l (𝓝 0)) :
    Tendsto (fun a => avg (allLabels (j a)) (f a)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hlt
    exact Eventually.of_forall fun a => hlt.trans_le
      (div_nonneg (sum_nonneg fun x _ => (hb a x).1) (by positivity))
  · intro b hgt
    obtain ⟨m,hm,G,hg,hlt⟩ := dense_witnesses hgt
    have hx := finite_vanish hj G (f := f) (fun u hu => he m u (hg u hu))
    have ht := hx.add ((fixed_weight h Gᶜ).comp hj)
    rw [zero_add] at ht
    filter_upwards [(tendsto_order.mp ht).2 b hlt] with a ha
    rw [← mass_compl _ G]
    refine lt_of_le_of_lt (add_le_add_right ?_ _) ha
    exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => (hb a x).2)) (by positivity)

/-- The moving threshold on the full family uses no rate of exhaustion. -/
theorem moving_full (h : ExactAverage)
    (hw : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u →
      Tendsto (largeMean (unitFamily u) Selmer.order 84) atTop (𝓝 0)) :
    Tendsto (largeMean allLabels Selmer.order 84) atTop (𝓝 0) := by
  refine full_from_witnessed (j := id) (f := tailWeight Selmer.order 84) h tendsto_id ?_ hw
  intro N x
  unfold tailWeight
  split
  · exact ⟨weight_nonneg x, le_rfl⟩
  · exact ⟨le_rfl, weight_nonneg x⟩

theorem moving_of_estimates (h : ExactAverage)
    (hw : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Moving.Estimates u)
    (hs : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u →
      ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N, 0 ≤ Moving.count x) :
    Tendsto (largeMean allLabels Selmer.order 84) atTop (𝓝 0) :=
  moving_full h (fun m _ u hu => Moving.weighted u (hw m u hu) (hs m u hu))

end TwoMarked.Corollary
