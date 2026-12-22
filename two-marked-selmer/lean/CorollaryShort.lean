import CorollaryMass
import Ordinary

/-!
# The short-prime part needs no second orbit count

On a witnessed cylinder a square at Y < p ≤ N^(1/84) places *all*
the integral representatives of its label in the bad set of the finite
sieve at any fixed cutoff P ≤ Y. Only the constant term of the weight
needs a separate, ordinary label count. Both terms vanish as Y and N
go to infinity, with no relation imposed between their rates.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust Comparison

theorem threshold_top : Tendsto (fun a : ℕ × ℕ => a.1) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k,0)] with a ha
  exact ha.1

theorem height_top : Tendsto (fun a : ℕ × ℕ => a.2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (0,k)] with a ha
  exact ha.2

theorem short_count {Y N : ℕ} (hY : 3 ≤ Y) :
    (((allLabels N).filter (Window.Small Y 84 N)).card:ℝ) ≤
      3240 * (((Nat.nthRoot 12 N:ℝ)+1)^8) * (1/Y) := by
  let H := Nat.nthRoot 12 N + 1
  let S := short Y 84 N
  have ha : (allLabels N).filter (Window.Small Y 84 N) ⊆ S.biUnion (Ordinary.squareBox H) := by
    intro x hx
    obtain ⟨hm,p,hp,hy,hn,hs⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,(mem_short (by decide)).mpr ⟨hp,hy,hn⟩,
      mem_filter.mpr ⟨Frequency.below_subset_raw N hm,hs⟩⟩
  have hs : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ≤ H := by
    intro p hp
    obtain ⟨hpr,hy,hn⟩ := (mem_short (by decide : 0 < 84)).mp hp
    have hk : p^12 ≤ N := (Nat.pow_le_pow_right hpr.pos (by decide : 12 ≤ 84)).trans hn
    exact ⟨hpr,hY.trans_lt hy,((Nat.le_nthRoot_iff (by decide)).mpr hk).trans (Nat.le_succ _)⟩
  refine (Nat.cast_le.mpr (card_le_card ha)).trans ((Ordinary.small_sum S hs).trans ?_)
  unfold H S
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (inverse_short _ _ (by omega)) (by positivity)

theorem short_fraction {m : ℕ} [NeZero m] (u : Quad m) :
    Tendsto (fun a : ℕ × ℕ =>
      (((unitFamily u a.2).filter (Window.Small a.1 84 a.2)).card:ℝ) /
        (unitFamily u a.2).card) atTop (𝓝 0) := by
  have hroot := Frequency.root_atTop.comp height_top
  have hi : Tendsto (fun a : ℕ × ℕ => (1:ℝ)/Nat.nthRoot 12 a.2) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hroot).const_div_atTop 1
  have ht : Tendsto (fun a : ℕ × ℕ => (1:ℝ)/a.1) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp threshold_top).const_div_atTop 1
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hb := ((((hi.const_add 1).pow 8).const_mul 3240).mul ht).div
    ((Moving.normalized_size u).comp height_top) (by positivity)
  rw [mul_zero, zero_div] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [threshold_top.eventually (eventually_ge_atTop 3),
    hroot.eventually (eventually_gt_atTop 0)] with a hY hH
  have hu : unitFamily u a.2 ⊆ allLabels a.2 := by
    rw [unitFamily, filter_cut]
    exact filter_subset ..
  have hpos : 0 < (Nat.nthRoot 12 a.2:ℝ) := Nat.cast_pos.mpr hH
  have hn : (Nat.nthRoot 12 a.2:ℝ) ≠ 0 := hpos.ne'
  have ht' := (Nat.cast_le.mpr (card_le_card (filter_subset_filter
    (Window.Small a.1 84 a.2) hu))).trans (short_count hY)
  have he : 1 + 1 / (Nat.nthRoot 12 a.2:ℝ) =
      ((Nat.nthRoot 12 a.2:ℝ)+1) / (Nat.nthRoot 12 a.2:ℝ) := by
    rw [add_div,div_self hn]
  simp only [Pi.div_apply, Function.comp_apply, he, div_pow]
  rw [← mul_div_assoc (3240:ℝ), div_mul_eq_mul_div, div_div_div_cancel_right₀ (pow_ne_zero 8 hn)]
  exact div_le_div_of_nonneg_right ht' (by positivity)


/-- This is the same bad-orbit input as for the finite sieve. The
representatives need only be controlled for each fixed cutoff separately. -/
def Control {m : ℕ} (u : Quad m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : ℕ) (O C : Type) (W : ℕ → Label → Window O C),
    ∀ᶠ N in atTop,
      (∀ x ∈ unitFamily u N, (W N x).Sound P x ∧
        Selmer.order x = 4 * ((W N x).classes.card+1)) ∧
      avg (unitFamily u N) (fun x => (W N x).badCount P 84 N x) < ε

theorem control_of_residue {m : ℕ} {u : Quad m} {O C : Type} {P : ℕ → ℕ}
    {W : ℕ → ℕ → Label → Window O C} (hp : Tendsto P atTop atTop)
    (hwin : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N, (W q N x).Sound (P q) x)
    (hsize : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N,
      Selmer.order x = 4 * ((W q N x).classes.card + 1))
    (hr : ResidueInputs (unitFamily u) 84 P W) : Control u := by
  obtain ⟨K,hK⟩ := hr.bad (by decide)
  have ht := (tendsto_natCast_atTop_atTop.comp hp).const_div_atTop K
  intro ε hε
  obtain ⟨q,hq⟩ := ((tendsto_order.mp ht).2 ε hε).exists
  refine ⟨P q,O,C,W q,?_⟩
  filter_upwards [hwin q,hsize q,hK q ε hq] with N hw hs hb
  exact ⟨fun x hx => ⟨hw x hx,hs x hx⟩,hb⟩

theorem Control.nonnegative {m : ℕ} {u : Quad m} (h : Control u) :
    ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N, 0 ≤ Moving.count x := by
  obtain ⟨P,O,C,W,he⟩ := h 1 zero_lt_one
  filter_upwards [he] with N hN x hx
  have hs := (hN.1 x hx).2
  rw [Moving.count,strict,hs]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (W N x).classes.card]

def shortWeight (a : ℕ × ℕ) (x : Label) : ℝ :=
  if Window.Small a.1 84 a.2 x then Moving.weight x else 0

theorem short_point {O C : Type} {P Y N : ℕ} (hy : P ≤ Y) {x : Label} (W : Window O C)
    (hw : W.Sound P x) (hc : Selmer.order x = 4 * (W.classes.card+1)) :
    shortWeight (Y,N) x ≤ (if Window.Small Y 84 N x then (20:ℝ) else 0) +
      4 * W.badCount P 84 N x := by
  change (if Window.Small Y 84 N x then Moving.weight x else 0) ≤ _
  split
  next h =>
    obtain ⟨p,hp,hgt,hN,hd⟩ := h
    have ha : Window.Small P 84 N x := ⟨p,hp,hy.trans_lt hgt,hN,hd⟩
    have he : W.raw.filter (W.Bad P 84 N x) = W.raw :=
      filter_eq_self.mpr fun _ _ => Or.inr ha
    have hk : (W.classes.card:ℝ) ≤ W.raw.card := by
      rw [← W.sum_full hw]
      calc
        _ ≤ ∑ _ ∈ W.raw, (1:ℝ) := sum_le_sum fun _ ho =>
          (W.full_le_truncated hw ho).trans (W.truncated_le_one hw ho)
        _ = _ := by simp
    rw [Window.badCount,he,Moving.weight,hc]
    push_cast
    linarith
  next h =>
    rw [Window.badCount]
    positivity

theorem short_witnessed {m : ℕ} [NeZero m] {u : Quad m} (h : Control u) :
    Tendsto (fun a : ℕ × ℕ => avg (unitFamily u a.2) (shortWeight a)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    refine Eventually.of_forall fun a => hb.trans_le (div_nonneg (sum_nonneg ?_) (by positivity))
    intro x _
    unfold shortWeight
    exact ite_nonneg (weight_nonneg x) le_rfl
  intro b hb
  obtain ⟨P,O,C,W,hbnd⟩ := h (b/8) (by positivity)
  have hsmall := (tendsto_order.mp (short_fraction u)).2 (b/40) (by positivity)
  filter_upwards [height_top.eventually hbnd,hsmall,
    threshold_top.eventually (eventually_ge_atTop P)] with a he hs hy
  have hle : avg (unitFamily u a.2) (shortWeight a) ≤
      20 * ((((unitFamily u a.2).filter (Window.Small a.1 84 a.2)).card:ℝ) /
        (unitFamily u a.2).card) + 4 * avg (unitFamily u a.2)
          (fun x => (W a.2 x).badCount P 84 a.2 x) := by
    have hf := sum_le_sum (s := unitFamily u a.2)
      (fun x hx => short_point (N := a.2) hy (W a.2 x) (he.1 x hx).1 (he.1 x hx).2)
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at hf
    rw [avg, avg, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_comm (20:ℝ)]
    exact div_le_div_of_nonneg_right hf (by positivity)
  linarith only [hle,he.2,hs]

def Beyond (Y : ℕ) (x : Label) :=
  ∃ p : ℕ, p.Prime ∧ Y < p ∧ p^2 ∣ (model x).Δ.natAbs

def tail (Y N : ℕ) :=
  avg (allLabels N) (fun x => if Beyond Y x then Moving.weight x else 0)

def Tight : Prop := Tendsto (fun a : ℕ × ℕ => tail a.1 a.2) atTop (𝓝 0)

theorem tight_of_bounds (h : ExactAverage)
    (hc : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Control u)
    (hw : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Moving.Estimates u) : Tight := by
  have hs := full_from_witnessed (f := shortWeight) h height_top (by
    intro a x
    unfold shortWeight
    split
    · exact ⟨weight_nonneg x,le_rfl⟩
    · exact ⟨le_rfl,weight_nonneg x⟩)
    (fun m _ u hu => short_witnessed (hc m u hu))
  have hl := (moving_of_estimates h hw (fun m _ u hu =>
    (hc m u hu).nonnegative)).comp height_top
  have ht := hs.add hl
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg
      (sum_nonneg fun x _ => ite_nonneg (weight_nonneg x) le_rfl) (by positivity)
  · refine Eventually.of_forall fun a => ?_
    simp only [tail, avg, largeMean, Function.comp_apply, ← add_div, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
    have hn := weight_nonneg x
    have h0 : 0 ≤ shortWeight a x := ite_nonneg hn le_rfl
    have h1 : 0 ≤ tailWeight Selmer.order 84 a.2 x := ite_nonneg hn le_rfl
    split
    next h =>
      obtain ⟨p,hp,hy,hd⟩ := h
      rcases le_or_gt (p^84) a.2 with hk | hk
      · have he : Window.Small a.1 84 a.2 x := ⟨p,hp,hy,hk,hd⟩
        rw [shortWeight, ite_eq_left he]
        exact le_add_of_nonneg_right h1
      · have he : Tail 84 a.2 x := ⟨p,hp,hk,hd⟩
        rw [tailWeight, ite_eq_left he]
        exact le_add_of_nonneg_left h0
    next => exact add_nonneg h0 h1

end TwoMarked.Corollary
