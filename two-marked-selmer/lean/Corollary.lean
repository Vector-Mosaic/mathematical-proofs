import CorollaryDensity
import CorollaryShort

/-!
# Fixed thresholds and infinitely many congruence restrictions

The limiting products use the same ordered label measure as the theorem.
The sieve estimate controls the loss in both the numerator and the
denominator. Only at the last step do we divide by the restricted count.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust

def contribution (s : Label → ℝ) (R : Set Label) (N : ℕ) : ℝ :=
  (∑ x ∈ below R N, s x) / (allLabels N).card

theorem sum_restricted (R : Set Label) (s : Label → ℝ) (N : ℕ) :
    (∑ x ∈ below R N, s x) = ∑ x ∈ allLabels N, if x ∈ R then s x else 0 := by
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_below,mem_filter,allLabels,Set.mem_univ]
  tauto

theorem contribution_one (R : Set Label) (N : ℕ) :
    contribution (fun _ => 1) R N = ((below R N).card:ℝ) / (allLabels N).card := by
  rw [contribution,sum_const,nsmul_eq_mul,mul_one]

/-- The finite-prime limits are taken only after the threshold is fixed. -/
theorem pass_to_limit {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {r : ℝ} {Y : ℕ}
    (ht : Tight) (hf : ∀ L, Tendsto (g L) atTop (𝓝 (v L)))
    (hv : Tendsto v atTop (𝓝 r))
    (h : ∀ L ≥ Y, ∀ N, f N ≤ g L N ∧ g L N ≤ f N + tail L N) :
    Tendsto f atTop (𝓝 r) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((tendsto_order.mp ht).2 (ε/3) he)
  obtain ⟨L,hl,hy,hv'⟩ := ((eventually_ge_atTop a.1).and
    ((eventually_ge_atTop Y).and ((Metric.tendsto_nhds.mp hv) (ε/3) he))).exists
  filter_upwards [eventually_ge_atTop a.2,(Metric.tendsto_nhds.mp (hf L)) (ε/3) he] with N hn hf'
  have ht' : tail L N < ε/3 := ha (L,N) ⟨hl,hn⟩
  rw [Real.dist_eq,abs_lt] at hv' hf' ⊢
  obtain ⟨h₁,h₂⟩ := h L hy N
  constructor <;> linarith

theorem contribution_limit (ht : Tight) (T : Tests) {Y : ℕ} (hp : T.Permits Y)
    (s : Label → ℝ) (c : ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ Moving.weight x)
    (hc : ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)),
      Tendsto (mass s U) atTop (𝓝 (c * density U))) :
    Tendsto (contribution s T.family) atTop (𝓝 (c * T.rate)) := by
  refine pass_to_limit (g := fun L => contribution s (T.through L)) (Y := Y) ht ?_
    (T.tendsto_partial.const_mul c) ?_
  · intro L
    obtain ⟨m,hm,U,hU,hd⟩ := T.through_crt L
    rw [hU,← hd]
    exact hc m U
  · intro L hy N
    rw [contribution,contribution,sum_restricted T.family,sum_restricted (T.through L)]
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro x _
      by_cases h : x ∈ T.family
      · have hu : x ∈ T.through L := T.through_iff.mpr (fun p hpr _ => h p hpr)
        rw [ite_eq_left h,ite_eq_left hu]
      · rw [ite_eq_right h]
        exact ite_nonneg (hs x).1 le_rfl
    · rw [tail,avg,← add_div,← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro x _
      have h0 : 0 ≤ if Beyond L x then Moving.weight x else 0 :=
        ite_nonneg (weight_nonneg x) le_rfl
      by_cases h : x ∈ T.through L
      · rw [ite_eq_left h]
        by_cases ha : x ∈ T.family
        · rw [ite_eq_left ha]
          exact le_add_of_nonneg_right h0
        · have hb : Beyond L x := by
            by_contra hn
            apply ha
            intro p hpr
            rcases le_or_gt p L with hle | hgt
            · exact T.through_iff.mp h p hpr hle
            · exact hp p hpr (hy.trans_lt hgt) x (fun hd => hn ⟨p,hpr,hgt,hd⟩)
          rw [ite_eq_right ha,zero_add,ite_eq_left hb]
          exact (hs x).2
      · rw [ite_eq_right h]
        exact add_nonneg (ite_nonneg (hs x).1 le_rfl) h0

theorem restricted_size (h : ExactAverage) (ht : Tight) (T : Tests) {Y : ℕ}
    (hp : T.Permits Y) :
    Tendsto (contribution size T.family) atTop (𝓝 (12 * T.rate)) := by
  refine contribution_limit ht T hp size 12 ?_ (fun _ _ => fixed_size h)
  exact fun x => ⟨Nat.cast_nonneg _,le_add_of_nonneg_left (by norm_num)⟩

theorem restricted_frequency (ht : Tight) (T : Tests) {Y : ℕ} (hp : T.Permits Y) :
    Tendsto (fun N => ((below T.family N).card:ℝ) / (allLabels N).card) atTop (𝓝 T.rate) := by
  have hc : ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)),
      Tendsto (mass (fun _ => 1) U) atTop (𝓝 (1 * density U)) := by
    intro m _ U
    rw [one_mul]
    exact (frequency U).congr' (Eventually.of_forall fun N => (contribution_one (cut U) N).symm)
  have hb : ∀ x, (0:ℝ) ≤ 1 ∧ 1 ≤ Moving.weight x := by
    intro x
    exact ⟨zero_le_one, le_add_of_le_of_nonneg (by norm_num) (by positivity)⟩
  have he := contribution_limit ht T hp _ _ hb hc
  rw [one_mul] at he
  exact he.congr' (Eventually.of_forall fun N => contribution_one T.family N)


theorem unrestricted_weight (h : ExactAverage) :
    Tendsto (fun N => avg (allLabels N) Moving.weight) atTop (𝓝 28) := by
  let U : Finset (Quad 1) := univ
  have he : cut U = Set.univ := by ext; simp [cut,U]
  have hd : density U = 1 := by rw [density,show U = univ from rfl,card_univ,card_quad]; norm_num
  have ht := fixed_weight h U
  rw [hd,mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  rw [mass,he]
  rfl

theorem squareFree_family (Y : ℕ) (x : Label) :
    x ∈ (squareFree Y).family ↔ ¬Beyond Y x := by
  constructor
  · rintro h ⟨p,hp,hy,hs⟩
    exact (squareFree_allows Y hp x).mp (h p hp) hy hs
  · intro h p hp
    exact (squareFree_allows Y hp x).mpr (fun hy hs => h ⟨p,hp,hy,hs⟩)

/-- The full denominator and weight 16 + #Sel₂ are retained, even at Y = 0. -/
theorem fixed_threshold (h : ExactAverage) (ht : Tight) (Y : ℕ) :
    Tendsto (tail Y) atTop (𝓝 (28 * (1 - product Y))) := by
  have hp : (squareFree Y).Permits Y :=
    fun _ hpr _ x hx => (squareFree_allows Y hpr x).mpr fun _ => hx
  have hn := contribution_limit ht (squareFree Y) hp Moving.weight 28
    (fun x => ⟨weight_nonneg x,le_rfl⟩) (fun _ _ => fixed_weight h)
  rw [product_eq,mul_sub,mul_one]
  refine ((unrestricted_weight h).sub hn).congr' (Eventually.of_forall fun N => ?_)
  rw [tail,avg,contribution,avg,sum_restricted (squareFree Y).family,← sub_div,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hb : Beyond Y x <;> simp [squareFree_family,hb]

theorem threshold_bound {Y : ℕ} (hY : 3 ≤ Y) :
    0 ≤ 28 * (1 - product Y) ∧
      28 * (1 - product Y) ≤ 30240 * Real.log 4 / (Y * Real.log Y) := by
  constructor
  · rw [product_eq]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (squareFree Y).rate_bound.2)
  · exact (mul_le_mul_of_nonneg_left (product_loss hY) (by norm_num : (0:ℝ) ≤ 28)).trans
      (le_of_eq (by ring))

theorem threshold_logarithm :
    Asymptotics.IsBigO atTop (fun Y : ℕ => 28 * (1 - product Y))
      (fun Y : ℕ => 1 / (Y * Real.log Y)) := by
  refine Asymptotics.IsBigO.of_bound (30240 * Real.log 4) ?_
  filter_upwards [eventually_ge_atTop 3] with Y hy
  have hl : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  obtain ⟨ha,hb⟩ := threshold_bound hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg (by positivity),mul_one_div]
  exact hb

/-- Each prime may impose its own fixed finite list of accepted residue
vectors modulo its own prime power. The denominator counts just the
nonsingular labels in the resulting intersection over all primes. -/
theorem large_mean (h : ExactAverage) (ht : Tight) (T : Tests) (hT : T.Large) :
    Tendsto (fun N =>
      (∑ x ∈ below T.family N, (Nat.card (Selmer.Sel₂ x):ℝ)) / (below T.family N).card)
      atTop (𝓝 12) := by
  obtain ⟨Y,hp⟩ := hT.2
  have hr := T.rate_positive hT
  have hden := restricted_frequency ht T hp
  have hm := (restricted_size h ht T hp).div hden hr.ne'
  rw [mul_div_cancel_right₀ _ hr.ne'] at hm
  refine hm.congr' ?_
  filter_upwards [(tendsto_order.mp hden).1 0 hr] with N hn
  have hn' : ((allLabels N).card:ℝ) ≠ 0 := by
    intro hz
    rw [hz,div_zero] at hn
    exact lt_irrefl _ hn
  exact div_div_div_cancel_right₀ hn' _ _

/-- Combined interface using only the finite-sieve controls and the
moving-range estimates on witnessed classes alongside the main theorem. -/
theorem corollaries (h : ExactAverage)
    (hc : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Control u)
    (hw : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Moving.Estimates u) :
    (∀ Y, Tendsto (tail Y) atTop (𝓝 (28 * (1 - product Y)))) ∧
    (Asymptotics.IsBigO atTop (fun Y : ℕ => 28 * (1 - product Y))
      (fun Y : ℕ => 1 / (Y * Real.log Y))) ∧
    ∀ T : Tests, T.Large →
      0 < T.rate ∧
      Tendsto (fun N => ((below T.family N).card:ℝ) / (allLabels N).card) atTop (𝓝 T.rate) ∧
      Tendsto (fun N => (∑ x ∈ below T.family N, (Nat.card (Selmer.Sel₂ x):ℝ)) /
        (below T.family N).card) atTop (𝓝 12) := by
  have ht := tight_of_bounds h hc hw
  refine ⟨fixed_threshold h ht,threshold_logarithm,?_⟩
  intro T hT
  obtain ⟨Y,hp⟩ := hT.2
  exact ⟨T.rate_positive hT,restricted_frequency ht T hp,large_mean h ht T hT⟩

end TwoMarked.Corollary
