import JacobianWeighted

/-! # The area formula for countable families of parameter charts -/
open MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.Area
variable {ι E F : Type}

def fibre (f : ι → E → F) (S : ι → Set E) (y : F) : Set (ι × E) :=
  {u | u.2 ∈ S u.1 ∧ f u.1 u.2 = y}

theorem count_sum [Countable ι] (f : ι → E → F) (S : ι → Set E) (y : F) :
    (∑' i, count (f i) (S i) y) = ((fibre f S y).encard : ℝ≥0∞) := by
  let P (i : ι) := S i ∩ f i ⁻¹' {y}
  let U (i : ι) := Prod.mk i '' P i
  have hu : fibre f S y = ⋃ i, U i := by
    ext ⟨i,x⟩
    simp [fibre,U,P]
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,_,rfl⟩ ⟨z,_,h⟩
    exact hij (congrArg Prod.fst h.symm)
  rw [hu,card_union hd]
  refine tsum_congr fun i => ?_
  have he : Function.Injective (Prod.mk i : E → ι × E) := fun _ _ h => congrArg Prod.snd h
  unfold U
  rw [he.encard_image]
  rfl

variable [MeasurableSpace E] [MeasurableSpace F] [Countable ι]
  [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [TopologicalSpace F] [BorelSpace F]
  {μ : Measure E} {ν : Measure F} {f : ι → E → F} {S : ι → Set E} {J : ℝ≥0∞}

theorem weighted_family (h : ∀ i, Scales μ ν (f i) (S i) J)
    (hm : ∀ i, MeasurableSet (S i)) {w : F → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, w y * ((fibre f S y).encard : ℝ≥0∞) ∂ν) =
      J * ∑' i, ∫⁻ x in S i, w (f i x) ∂μ := by
  have he : (fun y => w y * ((fibre f S y).encard : ℝ≥0∞)) =
      fun y => ∑' i, w y * count (f i) (S i) y := by
    funext y
    rw [ENNReal.tsum_mul_left,count_sum]
  rw [he,lintegral_tsum,← ENNReal.tsum_mul_left]
  · exact tsum_congr fun i => (h i).weighted (hm i) hw
  · exact fun i => (hw.mul ((h i).measurable_count (hm i))).aemeasurable

theorem family (h : ∀ i, Scales μ ν (f i) (S i) J)
    (hm : ∀ i, MeasurableSet (S i)) :
    (∫⁻ y, ((fibre f S y).encard : ℝ≥0∞) ∂ν) = J * ∑' i, μ (S i) := by
  simpa using weighted_family h hm (measurable_one : Measurable (1 : F → ℝ≥0∞))

theorem charts (h : ∀ i, Scales μ ν (f i) (S i) J)
    (hm : ∀ i, MeasurableSet (S i)) {T : Set F} (ht : MeasurableSet T) {e : ℕ}
    (hc : ∀ᵐ y ∂ν, ((fibre f S y).encard : ℝ≥0∞) = T.indicator (fun _ => (e : ℝ≥0∞)) y) :
    ν T * (e : ℝ≥0∞) = J * ∑' i, μ (S i) := by
  rw [← family h hm,lintegral_congr_ae hc,lintegral_indicator ht,setLIntegral_const,mul_comm]

theorem charts_real (h : ∀ i, Scales μ ν (f i) (S i) J)
    (hm : ∀ i, MeasurableSet (S i)) {T : Set F} (ht : MeasurableSet T) {e : ℕ}
    (hc : ∀ᵐ y ∂ν, ((fibre f S y).encard : ℝ≥0∞) = T.indicator (fun _ => (e : ℝ≥0∞)) y) :
    ν.real T * (e : ℝ) = J.toReal * (∑' i, μ (S i)).toReal := by
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_natCast] using
    congrArg ENNReal.toReal (charts h hm ht hc)

end TwoMarked.Jacobian.Area
