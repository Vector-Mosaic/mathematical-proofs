import RealCountWeight
import CovolumeUnfold

/-! # Integral of the reciprocal box cutoff

On each orbit chart the bounded weight pulls back along an equivariant map.
Increasing the box exhausts the covolume. No compactness of the domain of
integration is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace TwoMarked.RealCount

variable (Γ : Type) [Group Γ] [Countable Γ]
  {Y : Type} [MulAction Γ Y] [MeasurableSpace Y] [MeasurableConstSMul Γ Y]

def reach (A : Set Y) : Set Y := {y | (hits Γ A y).Nonempty}

theorem measurable_reach {A : Set Y} (ha : MeasurableSet A) : MeasurableSet (reach Γ A) := by
  have he : reach Γ A = ⋃ g : Γ, (fun y => g • y) ⁻¹' A := by
    ext y
    simp [reach, Set.Nonempty, hits]
  rw [he]
  exact MeasurableSet.iUnion fun g => ha.preimage (measurable_const_smul g)

theorem measurable_weight {A : Set Y} (ha : MeasurableSet A)
    (ht : ∀ y, (hits Γ A y).Finite) : Measurable (weight Γ A) := by
  have hcard : (fun y => ((hits Γ A y).ncard : ℝ)) =
      fun y => ∑' g : Γ, A.indicator (fun _ => (1 : ℝ)) (g • y) := by
    funext y
    rw [tsum_eq_sum (s := (ht y).toFinset) (fun g hg => by
      exact Set.indicator_of_notMem (show g • y ∉ A from mt (ht y).mem_toFinset.mpr hg) (fun _ => (1 : ℝ)))]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun g hg =>
      Set.indicator_of_mem (show g • y ∈ A from (ht y).mem_toFinset.mp hg) (fun _ => (1 : ℝ)))]
    rw [sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ (ht y)]
  have hmeas : Measurable (fun y => ((hits Γ A y).ncard : ℝ)) := by
    rw [hcard]
    exact Measurable.tsum fun g => (measurable_const.indicator ha).comp (measurable_const_smul g)
  exact Measurable.ite ha hmeas.inv measurable_const

variable {μ : Measure Y} [SMulInvariantMeasure Γ Y μ] {F : Set Y}

theorem weight_mass (hF : IsFundamentalDomain Γ F μ) {A : Set Y} (ha : MeasurableSet A)
    (ht : ∀ y, (hits Γ A y).Finite) :
    ∫⁻ y, ENNReal.ofReal (weight Γ A y) ∂μ = μ (reach Γ A ∩ F) := by
  apply Covolume.unfolded_mass hF _
    (measurable_weight Γ ha ht).ennreal_ofReal.aemeasurable (measurable_reach Γ ha)
  refine ae_of_all _ fun y => ?_
  rw [sum_weight_ennreal Γ A y (ht y)]
  by_cases h : y ∈ reach Γ A
  · rw [Set.indicator_of_mem h, ite_eq_left (show (hits Γ A y).Nonempty from h)]
  · rw [Set.indicator_of_notMem h, ite_eq_right (show ¬(hits Γ A y).Nonempty from h)]

theorem tendsto_weight_mass (hF : IsFundamentalDomain Γ F μ) (A : ℕ → Set Y)
    (ha : ∀ n, MeasurableSet (A n)) (ht : ∀ n y, (hits Γ (A n) y).Finite)
    (hm : Monotone A) (he : ∀ y, ∃ n, y ∈ A n) :
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (weight Γ (A n) y) ∂μ)
      atTop (𝓝 (μ F)) := by
  have hm' : Monotone (fun n => reach Γ (A n) ∩ F) := by
    intro i j h y hy
    obtain ⟨⟨g,hg⟩,hf⟩ := hy
    exact ⟨⟨g,hm h hg⟩,hf⟩
  have he' : (⋃ n, reach Γ (A n) ∩ F) = F := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · exact fun ⟨_,_,h⟩ => h
    · intro hy
      obtain ⟨n,hn⟩ := he y
      exact ⟨n,⟨1,by simpa only [hits, Set.mem_ofPred, one_smul]⟩,hy⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm'
  rw [he'] at h
  exact h.congr fun n => (weight_mass Γ hF (ha n) (ht n)).symm

theorem tendsto_orbit_integral {X : Type} [MulAction Γ X] (hF : IsFundamentalDomain Γ F μ)
    (v : Y → X) (hv : ∀ g : Γ, ∀ y, v (g • y) = g • v y)
    (A : ℕ → Set X) (ha : ∀ n, MeasurableSet (v ⁻¹' (A n)))
    (ht : ∀ n y, (hits Γ (A n) (v y)).Finite)
    (hm : Monotone A) (he : ∀ y, ∃ n, v y ∈ A n) :
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (weight Γ (A n) (v y)) ∂μ)
      atTop (𝓝 (μ F)) := by
  have hh : ∀ n y, hits Γ (v ⁻¹' A n) y = hits Γ (A n) (v y) := by
    intro n y
    ext g
    simp [hits, hv]
  have ht' : ∀ n y, (hits Γ (v ⁻¹' A n) y).Finite := by
    intro n y
    rw [hh]
    exact ht n y
  apply (tendsto_weight_mass Γ hF (fun n => v ⁻¹' A n) ha ht'
    (fun _ _ hij => Set.preimage_mono (hm hij)) he).congr
  intro n
  apply lintegral_congr
  intro y
  rw [weight, weight, hh]
  by_cases h : v y ∈ A n <;> simp [h]

end TwoMarked.RealCount

