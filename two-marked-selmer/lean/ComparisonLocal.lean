import Comparison
import RealCount
import WitnessReal
import WitnessMass
import Witness
import CovolumeProduct

/-!
# Local chart multiplicities and independent prime blocks

A chart records one allowed class over each label in its domain. Its image
is measured before inserting the reciprocal multiplicity. Summation uses
both stabilizer size and transformation multiplicity, which need not agree.
-/

noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace TwoMarked.Comparison

/-- Model an atlas of countably many branches with constant stabilizer
    order e and transformation multiplicity m on each branch. The label
    domains may overlap. The tensor cells are disjoint up to null sets. -/
structure Atlas (A T : Type) where
  labels : ℕ → Set A
  tensors : ℕ → Set T
  e : ℕ → ℕ
  m : ℕ → ℕ

namespace Atlas
variable {A T : Type} [MeasurableSpace A] [MeasurableSpace T] (D : Atlas A T)

/-- The local doubling data over almost every label. V is the total
    group volume, y the image volume. There are r times as many cosets
    of the doubling image as allowed classes. -/
def Doubling (a : A) (t r : ℝ) : Prop :=
  ∃ (F : Finset ℕ) (e : ℕ) (V y : ℝ),
    (∀ i, i ∈ F ↔ a ∈ D.labels i) ∧ (∀ i ∈ F, D.e i = e) ∧
    0 < e ∧ 0 < V ∧ (F.card : ℝ) * r * y = V ∧ (e : ℝ) * y = t * V

/-- Positive multiplicities, a disjoint measurable tensor partition,
    unweighted change of variables and the two compact group identities.
    η is restricted to the label condition. J includes group volume. -/
structure Sound (η : Measure A) (μ : Measure T) (w : T → ℝ) (J t r : ℝ) : Prop where
  label_meas : ∀ i, MeasurableSet (D.labels i)
  tensor_meas : ∀ i, MeasurableSet (D.tensors i)
  epos : ∀ i, 0 < D.e i
  mpos : ∀ i, 0 < D.m i
  wmeas : Measurable w
  disj : ∀ᵐ x ∂μ, (∀ i, x ∉ D.tensors i) ∨
    ∃ i, x ∈ D.tensors i ∧ ∀ j, x ∈ D.tensors j → j = i
  wt : ∀ᵐ x ∂μ, (∀ i, x ∈ D.tensors i → w x = 1 / (D.m i : ℝ)) ∧
    ((∀ i, x ∉ D.tensors i) → w x = 0)
  charts : ∀ i, μ.real (D.tensors i) * (D.e i : ℝ) =
    J * (D.m i : ℝ) * η.real (D.labels i)
  doubling : ∀ᵐ a ∂η, D.Doubling a t r

def left (i : ℕ) := (D.tensors i).indicator (fun _ => 1 / (D.m i : ℝ))
def right (i : ℕ) := (D.labels i).indicator (fun _ => 1 / (D.e i : ℝ))

variable {η : Measure A} {μ : Measure T} {w : T → ℝ} {J t r : ℝ}

omit [MeasurableSpace A] [MeasurableSpace T] in
theorem double_sum {a : A} (ha : D.Doubling a t r) (ht : 0 < t) (hr : 0 < r) :
    (∀ n, ‖∑ i ∈ Finset.range n, D.right i a‖ ≤ 1 / (t*r)) ∧
    Tendsto (fun n => ∑ i ∈ Finset.range n, D.right i a) atTop (𝓝 (1 / (t*r))) := by
  obtain ⟨F,e,V,y,hF,he,hepos,hV,h1,h2⟩ := ha
  have hq : (F.card : ℝ) * (1 / (e : ℝ)) = 1 / (t*r) := by
    have h : (F.card : ℝ) * t * r = (e : ℝ) := by
      apply mul_right_cancel₀ hV.ne'
      linear_combination (F.card : ℝ) * r * -h2 + (e : ℝ) * h1
    field_simp
    linarith
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, D.right i a) =
      ((Finset.range n ∩ F).card : ℝ) * (1 / (e : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ F
    · rw [right, Set.indicator_of_mem ((hF i).mp hi), ite_eq_left hi, he i hi]
    · rw [right, Set.indicator_of_notMem (mt (hF i).mpr hi), ite_eq_right hi]
  constructor
  · intro n
    rw [hs, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hq]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by positivity)
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (F.sup id)] with n hn
    have hsub : F ⊆ Finset.range n := fun i hi =>
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)
    rw [hs, Finset.inter_eq_right.mpr hsub, hq]

theorem tensor_sum (h : D.Sound η μ w J t r) :
    ∀ᵐ x ∂μ, (∀ n, ‖∑ i ∈ Finset.range n, D.left i x‖ ≤ 1) ∧
      Tendsto (fun n => ∑ i ∈ Finset.range n, D.left i x) atTop (𝓝 (w x)) := by
  filter_upwards [h.disj,h.wt] with x hx hw
  rcases hx with hn | ⟨i,hi,hu⟩
  · simp only [left, Set.indicator_of_notMem (hn _), Finset.sum_const_zero, hw.2 hn,
      norm_zero, zero_le_one, forall_const, true_and]
    exact tendsto_const_nhds
  have hs (n : ℕ) : (∑ j ∈ Finset.range n, D.left j x) =
      if i < n then 1 / (D.m i : ℝ) else 0 := by
    have he (j : ℕ) : x ∈ D.tensors j ↔ j = i :=
      ⟨hu j, fun hji => hji.symm ▸ hi⟩
    simp [left, Set.indicator, he, Finset.sum_ite_eq']
  constructor
  · intro n
    rw [hs]
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast h.mpos i)
    · simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    rw [hs, ite_eq_left hn, hw.1 i hi]


variable [IsFiniteMeasure η] [IsFiniteMeasure μ]

/-- No summability of the raw multiplicities is required. Both bounded
    partial sums count at most the full permitted fibre. -/
theorem cancel (h : D.Sound η μ w J t r) (ht : 0 < t) (hr : 0 < r) :
    (∫ x, w x ∂μ) = η.real Set.univ * (J / t / r) := by
  have hi (i : ℕ) : Integrable (D.left i) μ :=
    (integrable_const _).indicator (h.tensor_meas i)
  have hj (i : ℕ) : Integrable (D.right i) η :=
    (integrable_const _).indicator (h.label_meas i)
  have leftLim : Tendsto (fun n => ∫ x, ∑ i ∈ Finset.range n, D.left i x ∂μ)
      atTop (𝓝 (∫ x, w x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (integrable_finsetSum _ fun i _ => hi i).aestronglyMeasurable)
      (integrable_const _) (fun n => (D.tensor_sum h).mono fun _ e => e.1 n)
      ((D.tensor_sum h).mono fun _ e => e.2)
  have hd := h.doubling.mono fun _ ha => D.double_sum ha ht hr
  have rightLim : Tendsto (fun n => ∫ a, ∑ i ∈ Finset.range n, D.right i a ∂η)
      atTop (𝓝 (∫ _a, 1 / (t*r) ∂η)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1 / (t*r))
      (fun n => (integrable_finsetSum _ fun i _ => hj i).aestronglyMeasurable)
      (integrable_const _) (fun n => hd.mono fun _ e => e.1 n)
      (hd.mono fun _ e => e.2)
  have he (n : ℕ) : J * (∫ a, ∑ i ∈ Finset.range n, D.right i a ∂η) =
      ∫ x, ∑ i ∈ Finset.range n, D.left i x ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hj i), integral_finsetSum _ (fun i _ => hi i),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [right, left, integral_indicator (h.label_meas i), integral_indicator (h.tensor_meas i),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have he := h.epos i
    have hm := h.mpos i
    field_simp
    linear_combination -h.charts i
  rw [tendsto_nhds_unique leftLim ((rightLim.const_mul J).congr' (Eventually.of_forall he)),
    integral_const, smul_eq_mul]
  ring

end Atlas


/-! ## Finite blocks in the adelic probability measure -/

namespace LocalProduct
variable {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Independence is a theorem about the product measure. The only
    measurability requirements are on selected coordinates. -/
theorem factorize (s : Finset ℕ) (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i ∈ s, Measurable (w i)) :
    (∫ x, ∏ i ∈ s, w i (x i) ∂Measure.infinitePi μ) =
      ∏ i ∈ s, ∫ y, w i y ∂μ i := by
  let X (i : ℕ) := fun (x : ∀ j, Ω j) => x i
  have h : iIndepFun X (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun _ y => y) (fun _ => measurable_id)
  have hs := h.precomp (Subtype.val_injective (p := (· ∈ s)))
  have hm (i : ↥s) : Measurable (X i) := measurable_pi_apply i.val
  have he (i : ↥s) : (Measure.infinitePi μ).map (X i) = μ i :=
    Measure.infinitePi_map_eval μ i.val
  simp_rw [Finset.prod_subtype s (fun _ => Iff.rfl)]
  rw [hs.integral_fun_prod_comp (f := fun i => w i.val)
    (fun i => (hm i).aemeasurable) (fun i => (hw i i.property).aestronglyMeasurable)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← integral_map (hm i).aemeasurable (hw i i.property).aestronglyMeasurable, he]

/-- The auxiliary block is disjoint from the fixed block. -/
theorem two_blocks {s t : Finset ℕ} (hd : Disjoint s t)
    (u v : ∀ i, Ω i → ℝ) (hu : ∀ i ∈ s, Measurable (u i))
    (hv : ∀ i ∈ t, Measurable (v i)) :
    (∫ x, (∏ i ∈ s, u i (x i)) * (∏ i ∈ t, v i (x i)) ∂Measure.infinitePi μ) =
      (∏ i ∈ s, ∫ y, u i y ∂μ i) * ∏ i ∈ t, ∫ y, v i y ∂μ i := by
  let w (i : ℕ) := if i ∈ s then u i else v i
  have hs (i) (hi : i ∈ s) : w i = u i := ite_eq_left hi
  have ht (i) (hi : i ∈ t) : w i = v i := ite_eq_right (Finset.disjoint_right.mp hd hi)
  have hw (i) (hi : i ∈ s ∪ t) : Measurable (w i) := by
    rcases Finset.mem_union.mp hi with hx | hx
    · rw [hs i hx]; exact hu i hx
    · rw [ht i hx]; exact hv i hx
  have he := factorize μ (s ∪ t) w hw
  simp_rw [Finset.prod_union hd] at he
  have eqs (x : ∀ i, Ω i) : (∏ i ∈ s, w i (x i)) = ∏ i ∈ s, u i (x i) :=
    Finset.prod_congr rfl fun i hi => congrFun (hs i hi) (x i)
  have eqt (x : ∀ i, Ω i) : (∏ i ∈ t, w i (x i)) = ∏ i ∈ t, v i (x i) :=
    Finset.prod_congr rfl fun i hi => congrFun (ht i hi) (x i)
  simp_rw [eqs, eqt] at he
  apply he.trans
  apply congrArg₂ (· * ·) <;> apply Finset.prod_congr rfl <;> intro i hi
  · rw [hs i hi]
  · rw [ht i hi]

variable [∀ i, TopologicalSpace (Ω i)]

theorem valid_lift (i : ℕ) {w : Ω i → ℝ} (hw : Valid (μ i) w) (c : ℝ≥0∞) :
    Valid (c • Measure.infinitePi μ) (fun x => w (x i)) := by
  refine ⟨hw.meas.comp (measurable_pi_apply i), fun x => hw.bounds (x i), ?_⟩
  apply Measure.ae_smul_measure
  filter_upwards [(measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae hw.cont]
    with x hx
  exact hx.comp (continuous_apply i).continuousAt

end LocalProduct


/-- At p the tensor space carries a probability measure, and the label
    cylinder has Haar mass δ. Here q = 0 means no strict condition. -/
def Charts {T : Type} [MeasurableSpace T] (μ : Measure T) (w : T → ℝ)
    (δ : ℝ) (q p : ℕ) : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (η : Measure A) (D : Atlas A T),
    IsFiniteMeasure η ∧ η.real Set.univ = δ ∧
    D.Sound η μ w ((padicNorm p (48*4^8) : ℝ) * Covolume.groupLocal p)
      (padicNorm p 2 : ℝ) (if p = q then 4 else 1)

theorem Charts.integral {T : Type} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {w : T → ℝ} {δ : ℝ} {q p : ℕ} (h : Charts μ w δ q p)
    (hp : p.Prime) : (∫ x, w x ∂μ) = δ * Covolume.factorLocal q p := by
  obtain ⟨_,_,η,D,_,rfl,hs⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  have h2 : 0 < (padicNorm p 2 : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero (by norm_num)))
  exact D.cancel hs h2 (by split <;> norm_num)

/-- The real chart calculation in the same conventions. Tensor cells are
    counted after division by the real stabilizer and m = 1 suffices. -/
theorem real_chart {A T : Type} [MeasurableSpace A] [MeasurableSpace T]
    {η : Measure A} {μ : Measure T} [IsFiniteMeasure η] [IsFiniteMeasure μ]
    {w : T → ℝ} {D : Atlas A T}
    (h : D.Sound η μ w (|(48 : ℝ)*4^8| * Covolume.groupReal) 2 1) :
    (∫ x, w x ∂μ) = η.real Set.univ * Covolume.factorReal := by
  rw [D.cancel h (by norm_num) (by norm_num), div_one, Covolume.factorReal]

/-- Prime-indexed tensor coordinates. Non-prime coordinates can be singletons.
    The empirical measures carry unweighted main-body masses normalized
    by the actual number of labels. -/
structure Adelic (Ω : ℕ → Type) [∀ i, TopologicalSpace (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] where
  μ : ∀ p, Measure (Ω p)
  prob : ∀ p, IsProbabilityMeasure (μ p)
  density : ℕ → ℝ
  wt : ∀ p, Ω p → ℝ
  part : Partitions (∀ p, Ω p)
  emp : ℕ → Measure (∀ p, Ω p)

namespace Adelic
variable {Ω : ℕ → Type} [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
  (D : Adelic Ω)

attribute [local instance] Adelic.prob

def scale (P : ℕ) : ℝ := Covolume.factorReal / ∏ p ∈ (P+1).primesBelow, D.density p

def mass (P : ℕ) : Measure (∀ p, Ω p) :=
  ENNReal.ofReal (D.scale P) • Measure.infinitePi D.μ

def base (P : ℕ) (x : ∀ p, Ω p) : ℝ :=
  ∏ p ∈ (P+1).primesBelow, D.wt p (x p)

structure Sound (P q : ℕ) : Prop where
  prime_cut : 3 ≤ P
  positive : ∀ p : ℕ, p.Prime → 0 < D.density p
  large : ∀ p : ℕ, p.Prime → P < p → D.density p = 1
  regular : ∀ p : ℕ, p.Prime → Valid (D.μ p) (D.wt p)
  charts : ∀ p : ℕ, p.Prime → Charts (D.μ p) (D.wt p) (D.density p) q p
  finiteN : ∀ N, IsFiniteMeasure (D.emp N)
  counts : D.part.Counts (D.mass P) D.emp

variable {P q : ℕ}

theorem finite (P : ℕ) : IsFiniteMeasure (D.mass P) := by
  constructor
  rw [mass, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

theorem base_ok (h : D.Sound P q) : Valid (D.mass P) (D.base P) :=
  Valid.prod fun i hi => LocalProduct.valid_lift D.μ i
    (h.regular i (Nat.mem_primesBelow.mp hi).2) _

theorem density_pos (h : D.Sound P q) :
    0 < ∏ p ∈ (P+1).primesBelow, D.density p :=
  Finset.prod_pos fun i hi => h.positive i (Nat.mem_primesBelow.mp hi).2

theorem scale_nonneg (h : D.Sound P q) : 0 ≤ D.scale P := by
  unfold scale
  apply div_nonneg _ (D.density_pos h).le
  rw [Covolume.factorReal, Covolume.groupReal_eq]
  positivity

/-- Independence at the fixed and auxiliary primes, followed by cancellation
    of the actual label-cylinder density. -/
theorem integral_aux (h : D.Sound P q) (s : Finset ℕ) (hs : Auxiliary P s)
    (v : ∀ i, Ω i → ℝ) (hv : ∀ i ∈ s, Measurable (v i)) :
    (∫ x, D.base P x * (∏ i ∈ s, v i (x i)) ∂D.mass P) =
      (Covolume.factorReal * ∏ p ∈ (P+1).primesBelow, Covolume.factorLocal q p) *
        ∏ i ∈ s, ∫ y, v i y ∂D.μ i := by
  have hd : Disjoint (P+1).primesBelow s := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    exact (Nat.not_lt.mpr (Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hi).1)) (hs i hu).2
  have he : (∏ p ∈ (P+1).primesBelow, ∫ y, D.wt p y ∂D.μ p) =
      ∏ p ∈ (P+1).primesBelow, D.density p * Covolume.factorLocal q p := by
    apply Finset.prod_congr rfl
    intro i hi
    have hp := (Nat.mem_primesBelow.mp hi).2
    exact (h.charts i hp).integral hp
  rw [mass, integral_smul_measure, ENNReal.toReal_ofReal (D.scale_nonneg h), smul_eq_mul]
  unfold base
  rw [LocalProduct.two_blocks D.μ hd D.wt v
    (fun i hi => (h.regular i (Nat.mem_primesBelow.mp hi).2).meas) hv,
    he, Finset.prod_mul_distrib, scale, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (D.density_pos h).ne']

theorem integral_main (h : D.Sound P q) : (∫ x, D.base P x ∂D.mass P) =
    Covolume.factorReal * ∏ p ∈ (P+1).primesBelow, Covolume.factorLocal q p := by
  simpa using D.integral_aux h ∅ (by simp [Auxiliary]) D.wt (by simp)

theorem unrestricted {f : ℕ → ℝ} (h : D.Sound P 0)
    (hf : ∀ᶠ N in atTop, f N = ∫ x, D.base P x ∂D.emp N) :
    FixedCounts f (4 * volume P) :=
  ⟨_,_,_,D.part,D.mass P,D.emp,D.base P,D.finite P,h.finiteN,h.counts,
    (D.base_ok h).meas,(D.base_ok h).bounds,(D.base_ok h).cont,hf,
    (D.integral_main h).trans (Covolume.full_product h.prime_cut)⟩

theorem unramified (h : D.Sound P q) (hq : q ≤ P) {p : ℕ}
    (hp : p.Prime) (hlarge : P < p) :
    (∫ y, D.wt p y ∂D.μ p) = g p := by
  rw [(h.charts p hp).integral hp, h.large p hp hlarge, one_mul,
      Covolume.unramified hp (h.prime_cut.trans_lt hlarge) (by omega)]

end Adelic

/-- Restrict to a split label and a nonzero class. Of four classes exactly
    three survive the witness, so the ratio of total to allowed is 4/3. -/
def SplitCharts {T : Type} [MeasurableSpace T] (μ : Measure T) (w : T → ℝ)
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (η : Measure A) (D : Atlas A T),
    IsFiniteMeasure η ∧ η.real Set.univ = ((Witness.splitGood p).card : ℝ) / (p : ℝ)^4 ∧
    D.Sound η μ w ((padicNorm p (48*4^8) : ℝ) * Covolume.groupLocal p)
      (padicNorm p 2 : ℝ) (4 / 3)

theorem SplitCharts.integral {T : Type} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {w : T → ℝ} {p : ℕ} [Fact p.Prime]
    (h : SplitCharts μ w p) (hp : 101 ≤ p) :
    (∫ x, w x ∂μ) = ((Witness.splitGood p).card : ℝ) / (p : ℝ)^4 * (g p * (3/4)) := by
  obtain ⟨_,_,η,D,_,hη,hs⟩ := h
  have h2 : 0 < (padicNorm p 2 : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero (by norm_num)))
  have hu := Covolume.unramified (q := 0) (Fact.out : p.Prime) (by omega) (by omega)
  rw [D.cancel hs h2 (by norm_num), hη, ← hu, Covolume.factorLocal,
    ite_eq_right (by omega : p ≠ 0), div_one]
  ring

structure AuxiliaryData (Ω : ℕ → Type) where
  hit : ∀ p, Set (Ω p)
  irred : ℕ → Set (∀ p, Ω p)
  bound : ℕ
  cusp : ℕ → ℝ

namespace AuxiliaryData

variable {Ω : ℕ → Type} [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    (U : AuxiliaryData Ω) (D : Adelic Ω)

attribute [local instance] Adelic.prob

def success (p : ℕ) : Ω p → ℝ := (U.hit p).indicator (D.wt p)
def failure (p : ℕ) (x : Ω p) : ℝ := if x ∈ U.hit p then 0 else D.wt p x

def miss (p : ℕ) : ℝ := (∫ y, U.failure D p y ∂D.μ p) / g p

def body (P : ℕ) : Body (∀ p, Ω p) where
  parts := D.part
  mass := D.mass P
  emp := D.emp
  base := D.base P
  factor := fun p x => D.wt p (x p)
  hit := fun p => {x | x p ∈ U.hit p}
  irred := U.irred
  miss := U.miss D
  bound := U.bound
  cusp := U.cusp

structure Sound (P : ℕ) (f : ℕ → ℝ) : Prop where
  cut : P ≤ U.bound
  large : 100 ≤ U.bound
  regular : ∀ p : ℕ, p.Prime → U.bound < p → Valid (D.μ p) (U.success D p)
  split : ∀ p : ℕ, ∀ hp : p.Prime, U.bound < p →
    let _ : Fact p.Prime := ⟨hp⟩
    SplitCharts (D.μ p) (U.success D p) p
  irred_meas : ∀ N, MeasurableSet (U.irred N)
  forces : ∀ N, ∀ᵐ x ∂D.emp N, 0 < D.base P x →
    ∀ p : ℕ, p.Prime → U.bound < p → x p ∈ U.hit p → x ∈ U.irred N
  decomp : ∀ᶠ N in atTop, f N = (∫ x, (U.irred N).indicator (D.base P) x ∂D.emp N) + U.cusp N
  cusp_nonneg : ∀ N, 0 ≤ U.cusp N
  cusp_limit : Tendsto U.cusp atTop (𝓝 0)

variable {P q : ℕ} {f : ℕ → ℝ}

theorem failure_eq (p : ℕ) :
    U.failure D p = fun x => D.wt p x - U.success D p x := by
  ext x
  by_cases h : x ∈ U.hit p <;> simp [success, failure, h]

theorem valid_failure (h : D.Sound P q) (hu : U.Sound D P f)
    {p : ℕ} (hp : p.Prime) (hl : U.bound < p) : Valid (D.μ p) (U.failure D p) := by
  have hs := hu.regular p hp hl
  have ht := h.regular p hp
  constructor
  · rw [U.failure_eq]; exact ht.meas.sub hs.meas
  · intro x
    unfold failure
    split
    · exact ⟨le_refl _,zero_le_one⟩
    · exact ht.bounds x
  · rw [U.failure_eq]
    exact (ht.cont.and hs.cont).mono fun _ he => he.1.sub he.2


theorem g_pos {p : ℕ} (hp : p.Prime) : 0 < g p := by
  have h1 : (1 : ℝ) < (p : ℝ)^2 :=
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by decide)
  have h2 : 0 < 1 - 1 / (p : ℝ)^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr h1)
  exact pow_pos h2 _

theorem miss_bound (h : D.Sound P q) (hq : q ≤ P) (hu : U.Sound D P f)
    {p : ℕ} (hp : p.Prime) (hl : U.bound < p) : 0 ≤ U.miss D p ∧ U.miss D p ≤ 125/128 := by
  have hg := g_pos hp
  have hn : 101 ≤ p := Nat.succ_le_of_lt (hu.large.trans_lt hl)
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · exact div_nonneg (integral_nonneg (fun x => ((U.valid_failure D h hu hp hl).bounds x).1))
      hg.le
  · apply split_miss hp.pos (Witness.splitDensity hn)
    rw [miss, U.failure_eq, integral_sub (h.regular p hp).integrable
      (hu.regular p hp hl).integrable, D.unramified h hq hp (hu.cut.trans_lt hl),
      (hu.split p hp hl).integral hn]
    apply le_of_eq
    field_simp
    ring

theorem body_sound (h : D.Sound P q) (hq : q.Prime) (hle : q ≤ P)
    (hu : U.Sound D P f) : (U.body D P).Sound P f := by
  refine ⟨hu.cut, D.finite P, h.finiteN, h.counts, D.base_ok h, ?_, ?_, ?_, ?_,
    hu.irred_meas, hu.forces, hu.decomp, hu.cusp_nonneg, hu.cusp_limit⟩
  · intro p hp hl
    exact ⟨LocalProduct.valid_lift D.μ p (h.regular p hp) _,
      LocalProduct.valid_lift D.μ p (U.valid_failure D h hu hp hl) _⟩
  · exact fun _ hp hl => U.miss_bound D h hle hu hp hl
  · intro s hs
    have hs' : Auxiliary P s := fun p hp => ⟨(hs p hp).1, hu.cut.trans_lt (hs p hp).2⟩
    change (∫ x, D.base P x * (∏ i ∈ s, D.wt i (x i)) ∂D.mass P) = _
    rw [D.integral_aux h s hs' D.wt (fun i hi => (h.regular i (hs' i hi).1).meas),
      Covolume.strict_product h.prime_cut hq hle]
    exact congrArg (volume P * ·) (Finset.prod_congr rfl
      (fun i hi => D.unramified h hle (hs' i hi).1 (hs' i hi).2))
  · intro s hs
    have hs' : Auxiliary P s := fun p hp => ⟨(hs p hp).1, hu.cut.trans_lt (hs p hp).2⟩
    change (∫ x, D.base P x * (∏ i ∈ s, U.failure D i (x i)) ∂D.mass P) =
      volume P * ∏ i ∈ s, g i * U.miss D i
    rw [D.integral_aux h s hs' (U.failure D)
        (fun i hi => (U.valid_failure D h hu (hs i hi).1 (hs i hi).2).meas),
      Covolume.strict_product h.prime_cut hq hle]
    apply congrArg (volume P * ·)
    apply Finset.prod_congr rfl
    intro i hi
    rw [miss, mul_div_cancel₀ _ (g_pos (hs i hi).1).ne']

theorem witness (h : D.Sound P q) (hq : q.Prime) (hle : q ≤ P) (hu : U.Sound D P f) :
    WitnessInputs P f :=
  ⟨_,_,_,U.body D P,U.body_sound D h hq hle hu⟩

end AuxiliaryData

namespace Atlas

/-- Convert the actual local quotient index into the doubling hypothesis.
    F enumerates the branches above a label. r is 1 in the unrestricted
    case, 4 for the strict zero class and 4/3 in the witness. -/
theorem padic_doubling {A T : Type} (D : Atlas A T) {a : A} {p : ℕ} [hp : Fact p.Prime]
    (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (r : ℝ) (F : Finset ℕ)
    (hl : ∀ i, i ∈ F ↔ a ∈ D.labels i)
    (he : ∀ i ∈ F, D.e i = Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2))
    (hc : (F.card : ℝ) * r =
      Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range)) :
    D.Doubling a (padicNorm p 2 : ℝ) r := by
  let G := W.toAffine.Point
  let C := G ⧸ (nsmulAddMonoidHom (α := G) 2).range
  obtain ⟨hf,ht,h⟩ := Witness.local_formula p W
  have hn : (0 : ℝ) < Nat.card C := by exact_mod_cast (Nat.card_pos (α := C))
  refine ⟨F,Nat.card (Submodule.torsionBy ℤ G 2),(Nat.card C : ℝ),1,hl,he,
    Nat.card_pos, hn, ?_, ?_⟩
  · rw [mul_one]; exact hc
  have hu : (padicNorm p 2 : ℝ) = if p = 2 then (2 : ℝ)⁻¹ else 1 := by
    simpa [Covolume.primeNorm] using Covolume.primeNorm_eq hp.out Nat.prime_two
  have hh : Nat.card C = Nat.card (Submodule.torsionBy ℤ G 2) * (if p=2 then 2 else 1) := h
  rw [hu,hh,Nat.cast_mul,mul_one]
  split <;> norm_num; ring

end Atlas


/-- At the real place take one branch per class modulo doubling. -/
theorem Atlas.real_doubling {A T : Type} (D : Atlas A T) {a : A}
    (W : WeierstrassCurve ℝ) [W.IsElliptic] (F : Finset ℕ)
    (hl : ∀ i, i ∈ F ↔ a ∈ D.labels i)
    (he : ∀ i ∈ F, D.e i = Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2))
    (hc : F.card = Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom
      (α := W.toAffine.Point) 2).range)) :
    D.Doubling a 2 1 := by
  let G := W.toAffine.Point
  let C := G ⧸ (nsmulAddMonoidHom (α := G) 2).range
  obtain ⟨hf,ht,h⟩ := Witness.real_formula W
  have hn : (0 : ℝ) < Nat.card C := by exact_mod_cast (Nat.card_pos (α := C))
  refine ⟨F,Nat.card (Submodule.torsionBy ℤ G 2),(Nat.card C : ℝ),1,hl,he,
    Nat.card_pos, hn, ?_, ?_⟩
  · rw [mul_one,mul_one,hc]
  · rw [mul_one]; exact_mod_cast h.symm


/-! ## From real lattice cosets to unweighted finite counts -/

/-- Real truncations and normalization. den N is number of labels divided by
    R(N)^16. The tensor index can be any fixed ordering of the 16 entries. -/
structure Grid (I : Type) where
  R : ℕ → ℝ
  den : ℕ → ℝ
  arch : ℝ
  trunc : ℕ → (I → ℝ) → ℝ

namespace Grid

variable {I : Type} [Fintype I] [DecidableEq I] (G : Grid I)

def coset {m : ℕ} (r : I → ZMod m) (k N : ℕ) : ℝ :=
  ((∑' z : I → ℤ, G.trunc k (fun i => ((m : ℝ) * z i + (r i).val) / G.R N))
    / G.R N ^ Fintype.card I) / G.den N

/-- Increasing truncation accuracy. At any fixed truncation, an eventual
    bound suffices. The threshold may depend on the modulus and on k. -/
def Approaches {m : ℕ} (r : I → ZMod m) (f : ℕ → ℝ) : Prop :=
  ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ k, ∀ᶠ N in atTop, |f N - G.coset r k N| ≤ err k

structure Sound (δ : ℝ) : Prop where
  pos : 0 < G.arch
  density : 0 < δ
  radius : Tendsto G.R atTop atTop
  labels : Tendsto G.den atTop (𝓝 (G.arch * δ))
  compact : ∀ k, ∃ A B : ℝ, (∀ x, A < ‖x‖ → G.trunc k x = 0) ∧
    (∀ x, ‖G.trunc k x‖ ≤ B) ∧ (∀ᵐ x, ContinuousAt (G.trunc k) x)
  total : Tendsto (fun k => ∫ x, G.trunc k x) atTop (𝓝 (G.arch * Covolume.factorReal))

variable {δ : ℝ} {m : ℕ} [NeZero m]

theorem coset_limit (h : G.Sound δ) (r : I → ZMod m) (k : ℕ) :
    Tendsto (G.coset r k) atTop
      (𝓝 (((∫ x, G.trunc k x) / (m : ℝ)^Fintype.card I) / (G.arch * δ))) := by
  obtain ⟨_,_,hf,hb,hc⟩ := h.compact k
  exact (RealCount.tendsto_coset hf hb hc G.R h.radius m r).div h.labels
    (mul_pos h.pos h.density).ne'

theorem cell_limit (h : G.Sound δ) (r : I → ZMod m) {f : ℕ → ℝ}
    (ha : G.Approaches r f) :
    Tendsto f atTop (𝓝 (Covolume.factorReal / δ / (m : ℝ)^Fintype.card I)) := by
  obtain ⟨err,he,hb⟩ := ha
  have ht := (h.total.div_const ((m : ℝ)^Fintype.card I)).div_const (G.arch * δ)
  have hc : G.arch * Covolume.factorReal / (m : ℝ)^Fintype.card I /
      (G.arch * δ) = Covolume.factorReal / δ / (m : ℝ)^Fintype.card I := by
    have hp := h.pos
    have hd := h.density
    have hm : 0 < m := NeZero.pos _
    field_simp
  rw [hc] at ht
  apply tendsto_order.mpr
  constructor
  · intro b hlt
    have hl := ht.sub he
    rw [sub_zero] at hl
    obtain ⟨k,hk⟩ := ((tendsto_order.mp hl).1 b hlt).exists
    filter_upwards [(tendsto_order.mp ((G.coset_limit h r k).sub_const (err k))).1 b hk,
      hb k] with N hn hN
    exact hn.trans_le (by linarith only [(abs_le.mp hN).1])
  · intro b hgt
    have hu := ht.add he
    rw [add_zero] at hu
    obtain ⟨k,hk⟩ := ((tendsto_order.mp hu).2 b hgt).exists
    filter_upwards [(tendsto_order.mp ((G.coset_limit h r k).add_const (err k))).2 b hk,
      hb k] with N hn hN
    exact lt_of_le_of_lt (by linarith only [(abs_le.mp hN).2]) hn

end Grid

namespace Adelic
variable {Ω : ℕ → Type} [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
  (D : Adelic Ω)

attribute [local instance] Adelic.prob

/-- A residue cell is a finite product of local balls, with the inverse
    power of the local modulus as its normalized Haar mass. -/
def LocalCell (A : Set (∀ p, Ω p)) (m d : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (v : ℕ → ℕ) (u : ∀ i, Set (Ω i)),
    m = (∏ i ∈ s, v i) ∧ A = (s : Set ℕ).pi u ∧
      ∀ i ∈ s, MeasurableSet (u i) ∧ (D.μ i).real (u i) = 1 / (v i : ℝ)^d

theorem local_cell_mass {A : Set (∀ p, Ω p)} {m d P : ℕ}
    (h : D.LocalCell A m d) (hp : 0 ≤ D.scale P) :
    (D.mass P).real A = D.scale P / (m : ℝ)^d := by
  obtain ⟨s,v,u,rfl,rfl,hv⟩ := h
  rw [mass, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hp, measureReal_def,
      Measure.infinitePi_pi _ (fun i hi => (hv i hi).1), ENNReal.toReal_prod]
  have he : ∏ i ∈ s, (D.μ i (u i)).toReal = ∏ i ∈ s, 1 / (v i : ℝ)^d :=
    Finset.prod_congr rfl (fun i hi => (hv i hi).2)
  rw [he, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow,
    Nat.cast_prod, mul_one_div]


/-- Each residue cell of the empirical measure can be compared to a fixed
    lattice coset for every real truncation. This theorem supplies the
    unweighted fixed-residue hypothesis of Adelic.Sound. -/
theorem counts_of_grid {P : ℕ} {I : Type} [Fintype I] [DecidableEq I] (G : Grid I)
    (hg : G.Sound (∏ p ∈ (P+1).primesBelow, D.density p))
    (hcell : ∀ n i, ∃ (m : ℕ) (_ : NeZero m) (r : I → ZMod m),
      D.LocalCell (D.part.residue n i) m (Fintype.card I) ∧
      G.Approaches r (fun N => (D.emp N).real (D.part.residue n i))) :
    D.part.Counts (D.mass P) D.emp := by
  intro n i
  obtain ⟨m,_,r,hs,hr⟩ := hcell n i
  have hp : 0 ≤ D.scale P := by
    apply div_nonneg _ hg.density.le
    rw [Covolume.factorReal, Covolume.groupReal_eq]
    positivity
  rw [D.local_cell_mass hs hp]
  exact G.cell_limit hg r hr

end Adelic

/-- Every fibre of a measurable finite quotient of a compact group has
    the same normalized mass. -/
theorem quotient_mass {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype F]
    [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] (π : G →+ F)
    (hp : Function.Surjective π) (hm : ∀ r, MeasurableSet (π ⁻¹' {r})) (r : F) :
    μ.real (π ⁻¹' {r}) = 1 / Fintype.card F := by
  let U (s : F) := π ⁻¹' {s}
  have hs (s : F) : μ.real (U s) = μ.real (U r) := by
    obtain ⟨g,hg⟩ := hp (r-s)
    have hh : U s = (fun x => x + g) ⁻¹' U r := by
      ext x
      simp [U,hg, ← eq_sub_iff_add_eq]
    rw [measureReal_def, measureReal_def, hh, measure_preimage_add_right]
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun _ hi hj => h ((hi : π _ = i).symm.trans hj))
  have he := measureReal_iUnion_fintype (μ := μ) hdis hm
  have hu : (⋃ i, U i) = Set.univ := by ext x; simp [U]
  rw [hu, measureReal_def, measure_univ, ENNReal.toReal_one] at he
  rw [Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm] at he
  exact (eq_div_iff (by positivity)).mpr he.symm


namespace PadicCell

variable {I : Type} {p : ℕ} [Fact p.Prime]

def reduce (n : ℕ) : (I → ℤ_[p]) →+ (I → ZMod (p^n)) where
  toFun x i := PadicInt.toZModPow n (x i)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem onto (n : ℕ) : Function.Surjective (reduce (I := I) (p := p) n) := by
  intro r
  refine ⟨fun i => ((r i).val : ℤ_[p]), ?_⟩
  ext i
  exact (map_natCast (PadicInt.toZModPow n) (r i).val).trans (ZMod.natCast_zmod_val _)

theorem fibre (n : ℕ) (y : I → ℤ_[p]) :
    (reduce n ⁻¹' {reduce n y}) =
      ⋂ i, {x : I → ℤ_[p] | ‖x i - y i‖ ≤ (p : ℝ)^(-(n : ℤ))} := by
  ext x
  change reduce n x = reduce n y ↔ _
  rw [funext_iff, Set.mem_iInter]
  apply forall_congr'
  intro i
  change PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i) ↔
    ‖x i - y i‖ ≤ (p : ℝ)^(-(n : ℤ))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

theorem closed (n : ℕ) (r : I → ZMod (p^n)) : IsClosed (reduce n ⁻¹' {r}) := by
  obtain ⟨y,rfl⟩ := onto n r
  rw [fibre]
  apply isClosed_iInter
  intro i
  exact isClosed_le (by fun_prop) continuous_const

theorem mass [Fintype I] [DecidableEq I] [MeasurableSpace (I → ℤ_[p])]
    [OpensMeasurableSpace (I → ℤ_[p])] [MeasurableAdd (I → ℤ_[p])]
    (μ : Measure (I → ℤ_[p])) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
    (n : ℕ) (r : I → ZMod (p^n)) :
    μ.real (reduce n ⁻¹' {r}) = 1 / ((p^n : ℕ) : ℝ) ^ Fintype.card I := by
  rw [quotient_mass μ _ (onto n) (fun r => (closed n r).measurableSet),
    Fintype.card_fun, ZMod.card, Nat.cast_pow]

end PadicCell


/-- One coordinate at every precision. The density of a fibre is proved
    from translation invariance for a p-adic coordinate. -/
structure Digit (X : Type) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℕ) where
  modulus : ℕ → ℕ
  pos : ∀ n, 0 < modulus n
  code : ∀ n, X → Fin ((modulus n)^d)
  meas : ∀ n i, MeasurableSet (code n ⁻¹' {i})
  mass : ∀ n i, μ.real (code n ⁻¹' {i}) = 1 / (modulus n : ℝ)^d
  shrink : ∀ x : X, ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y, code n y = code n x → y ∈ U

namespace Digit

def unit (μ : Measure Unit) [IsProbabilityMeasure μ] (d : ℕ) : Digit Unit μ d where
  modulus := fun _ => 1
  pos := fun _ => zero_lt_one
  code := fun _ _ => ⟨0,by simp⟩
  meas := fun _ _ => Set.toFinite _ |>.measurableSet
  mass := by
    intro n i
    have hi : (⟨0,by simp⟩ : Fin (1^d)) = i := Fin.ext (by change (0 : ℕ) = i.val; have he : i.val < 1 := i.isLt.trans_eq (one_pow d); omega)
    simp [hi,measureReal_def]
  shrink := by
    intro x U hU
    exact Eventually.of_forall fun y z _ => Subsingleton.elim x z ▸ mem_of_mem_nhds hU

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime]

def encode (p n : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    (I → ZMod (p^n)) ≃ Fin ((p^n)^Fintype.card I) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,ZMod.card])

def padic [MeasurableSpace (I → ℤ_[p])] [OpensMeasurableSpace (I → ℤ_[p])]
    [MeasurableAdd (I → ℤ_[p])] (μ : Measure (I → ℤ_[p]))
    [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] :
    Digit (I → ℤ_[p]) μ (Fintype.card I) where
  modulus := fun n => p^n
  pos := fun n => pow_pos hp.out.pos n
  code := fun n y => encode p n I (PadicCell.reduce n y)
  meas := by
    intro n i
    have he : (fun y : I → ℤ_[p] => encode p n I (PadicCell.reduce n y)) ⁻¹' {i} =
        PadicCell.reduce n ⁻¹' {(encode p n I).symm i} := by
      ext y; exact (encode p n I).eq_symm_apply.symm
    rw [he]
    exact (PadicCell.closed _ _).measurableSet
  mass := by
    intro n i
    have he : (fun y : I → ℤ_[p] => encode p n I (PadicCell.reduce n y)) ⁻¹' {i} =
        PadicCell.reduce n ⁻¹' {(encode p n I).symm i} := by
      ext y; exact (encode p n I).eq_symm_apply.symm
    rw [he]
    exact PadicCell.mass μ _ _
  shrink := by
    intro x U hU
    obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp hU
    have h1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ h1)
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn
    intro y hy
    apply hh
    rw [Metric.mem_ball, dist_eq_norm]
    apply lt_of_le_of_lt _ hn
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    have hf : y ∈ PadicCell.reduce n ⁻¹' {PadicCell.reduce n x} :=
      (encode p n I).injective hy
    rw [PadicCell.fibre,Set.mem_iInter] at hf
    simpa only [Set.mem_ofPred_eq, zpow_neg, zpow_natCast, inv_pow, Pi.sub_apply] using hf


section Product

variable {Ω : ℕ → Type} [∀ i, TopologicalSpace (Ω i)] [∀ i, MeasurableSpace (Ω i)]
    {d : ℕ} {μ : ∀ i, Measure (Ω i)} (C : ∀ i, Digit (Ω i) (μ i) d)

abbrev Keys (n : ℕ) := (p : Fin n) → Fin (((C p).modulus n)^d)

def codes (n : ℕ) (x : ∀ i, Ω i) : Keys C n := fun p => (C p).code n (x p)

def joint (n : ℕ) (x : ∀ i, Ω i) : Fin (Fintype.card (Keys C n)) :=
  Fintype.equivFin (Keys C n) (codes C n x)

theorem joint_meas (n : ℕ) : Measurable (joint C n) := by
  apply (measurable_of_countable (Fintype.equivFin (Keys C n))).comp
  exact Measurable.of_eval fun p =>
    (measurable_to_countable' ((C p).meas n)).comp (measurable_pi_apply p.val)

/-- Product topology handles the simultaneous growth of both the number
    of primes and the local precisions. -/
theorem joint_shrink (x : ∀ i, Ω i) (U : Set (∀ i, Ω i)) (hu : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∀ y, joint C n y = joint C n x → y ∈ U := by
  have ht (n : ℕ) : ∃ y, joint C n y = joint C n x ∧
      (y ∈ U → ∀ z, joint C n z = joint C n x → z ∈ U) := by
    by_cases hs : ∀ z, joint C n z = joint C n x → z ∈ U
    · exact ⟨x,rfl,fun _ => hs⟩
    push Not at hs
    obtain ⟨z,hz,h⟩ := hs
    exact ⟨z,hz,fun h' => (h h').elim⟩
  choose y hy hk using ht
  have h : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_def.mpr
    intro V hv
    filter_upwards [(C i).shrink (x i) V hv, eventually_gt_atTop i] with n hn hi
    exact hn (y n i) (congrFun ((Fintype.equivFin (Keys C n)).injective (hy n)) ⟨i,hi⟩)
  exact (h.eventually hu).mono fun n hn => hk n hn

def parts : Partitions (∀ i, Ω i) where
  arity n := Fintype.card (Keys C n)
  code := joint C
  meas := joint_meas C
  shrink := joint_shrink C


def modulusAt (n : ℕ) := ∏ p ∈ Finset.range n, (C p).modulus n

theorem modulus_pos (n : ℕ) : 0 < modulusAt C n :=
  Finset.prod_pos (fun p _ => (C p).pos n)

theorem cells (D : Adelic Ω) (B : ∀ i, Digit (Ω i) (D.μ i) d)
    (n : ℕ) (i : Fin (Fintype.card (Keys B n))) :
    D.LocalCell ((parts B).residue n i) (modulusAt B n) d := by
  let r := (Fintype.equivFin (Keys B n)).symm i
  let u (p : ℕ) : Set (Ω p) :=
    if h : p < n then (B p).code n ⁻¹' {r ⟨p,h⟩} else Set.univ
  refine ⟨Finset.range n, fun p => (B p).modulus n, u, rfl, ?_, ?_⟩
  · ext x
    change Fintype.equivFin (Keys B n) (codes B n x) = i ↔ _
    rw [← Equiv.eq_symm_apply, Set.mem_pi, funext_iff]
    constructor
    · intro hx p hp
      have hl := Finset.mem_range.mp hp
      dsimp only [u]
      rw [dite_eq_left hl]
      exact hx ⟨p,hl⟩
    · intro hx p
      have hy := hx p (Finset.mem_range.mpr p.isLt)
      dsimp only [u] at hy
      rw [dite_eq_left p.isLt] at hy
      exact hy
  · intro p hp
    dsimp only [u]
    rw [dite_eq_left (Finset.mem_range.mp hp)]
    exact ⟨(B p).meas _ _, (B p).mass _ _⟩

end Product

/-- The residue-mass input for Adelic.Sound from the actual finite
    coordinate codes. The remaining grid matching is a geometric statement
    about the chosen representative counts and fixed real truncations. -/
theorem count_cells {Ω : ℕ → Type} [∀ i, TopologicalSpace (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] {P : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (D : Adelic Ω) (B : ∀ i, Digit (Ω i) (D.μ i) (Fintype.card J))
    (hp : D.part = parts B) (G : Grid J)
    (hg : G.Sound (∏ p ∈ (P+1).primesBelow, D.density p))
    (hs : ∀ n i, ∃ r : J → ZMod (modulusAt B n),
      G.Approaches r (fun N => (D.emp N).real ((parts B).residue n i))) :
    D.part.Counts (D.mass P) D.emp := by
  apply D.counts_of_grid G hg
  rw [hp]
  intro n i
  obtain ⟨r,hr⟩ := hs n i
  exact ⟨modulusAt B n, ⟨(modulus_pos B n).ne'⟩, r, cells D B n i, hr⟩

end Digit

#print axioms Atlas.cancel
#print axioms Atlas.padic_doubling
#print axioms Atlas.real_doubling
#print axioms Digit.padic
#print axioms Digit.count_cells
#print axioms Adelic.unrestricted
#print axioms AuxiliaryData.witness

end TwoMarked.Comparison

