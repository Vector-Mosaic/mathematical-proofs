import SectionAtlasNear
import DescentLocalMass
import LocalLiftRealHeight
import QuarticGapLocal

/-!
# Compact orbit representatives for the two kinds of local field

At the real place the bound grows with the weight of the label. For
p-adic labels the common dilation by four places a representative of
every soluble orbit in the unit box, even at p = 2.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

def box {K : Type} [NontriviallyNormedField K] (r : ℝ) : Set (Mat K) :=
  {B | ∀ i j, ‖B i j‖ ≤ r}

theorem box_compact {K : Type} [NontriviallyNormedField K] [ProperSpace K] {r : ℝ}
    (hr : 0 ≤ r) : IsCompact (box (K:=K) r) := by
  have h : box (K:=K) r = pack.symm '' Metric.closedBall (0 : V K) r := by
    ext B
    constructor
    · intro hb
      refine ⟨pack B,?_,pack.symm_apply_apply B⟩
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]
      exact fun i => hb _ _
    · rintro ⟨v,hv,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr] at hv
      exact fun i j => hv (pos.symm (i,j))
  rw [h]
  exact (isCompact_closedBall _ _).image unpack_continuous

theorem smooth_real : Smooth (K:=ℝ) :=
  fun hg hl => Jacobian.smooth_real (label_iff.mp hl) hg.1 hg.2

theorem smooth_padic (p : ℕ) [Fact p.Prime] : Smooth (K:=ℚ_[p]) :=
  fun hg hl => Jacobian.smooth_padic (label_iff.mp hl) hg.1 hg.2

theorem real_bound {a : Y ℝ} (hg : Good a) {c : ℝ} (hc : 1 ≤ c)
    (ha : ‖scale 4 a‖ ≤ c) : BoundedBy (box (64*c)) a := by
  have h₀ := le_self_pow₀ hc (show 2 ≠ 0 by decide)
  have h₁ : 1 ≤ c^2 := hc.trans h₀
  have hb (i : Fin 4) : |scale 4 a i| ≤ c^2 :=
    (norm_le_pi_norm (scale 4 a) i).trans (ha.trans h₀)
  intro B hl hs
  obtain ⟨P,hP⟩ := exists_class hg.1 hg.2 (label_iff.mp hl) hs
  obtain ⟨A,hA,k,hk⟩ := RealPlace.rescale_bound (zero_lt_one.trans_le hc) (hb 0)
    ((hb 1).trans (le_self_pow₀ h₁ (by decide))) ((hb 2).trans (le_self_pow₀ h₁ (by decide)))
    ((hb 3).trans (le_self_pow₀ h₁ (by decide))) hg.1 P
  obtain ⟨g,hg⟩ := hP A hA
  refine ⟨k*g,?_⟩
  rw [mul_smul,hg]
  exact hk

theorem real_bound_near {a : Y ℝ} (hg : Good a) :
    ∃ r, 0 ≤ r ∧ ∀ᶠ b in 𝓝 a, BoundedBy (box r) b := by
  let c := ‖scale 4 a‖ + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨64*c,by positivity,?_⟩
  have hn : ∀ᶠ b in 𝓝 a, ‖scale 4 b‖ < c :=
    (scale (4:ℝ)).continuous.norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one _)
  filter_upwards [hn,good_near hg] with b hb hgb
  exact real_bound hgb hc hb.le

theorem labels_coordinates {K : Type} (a : Y K) : labels (a 0,a 1,a 2,a 3) = a := by
  funext i
  fin_cases i <;> rfl

theorem params_eq {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (a : Y K) :
    params a = dilate 4 (a 0,a 1,a 2,a 3) := by
  have h := scale_labels 4 (a 0,a 1,a 2,a 3)
  rw [labels_coordinates] at h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3)))

variable {p : ℕ} [Fact p.Prime] {a : Y ℚ_[p]}

theorem padic_bound (hg : Good a) (ha : ∀ i, ‖a i‖ ≤ 1) :
    BoundedBy (box 1) a := by
  intro B hl hs
  have he := params_eq a
  have H : ∃ P : (modelAt a).toAffine.Point,
      ∀ C, Represents P C → ∃ g : G ℚ_[p], g • B = C :=
    exists_class hg.1 hg.2 (label_iff.mp hl) hs
  change ∃ P : (E (params a).1 (params a).2.1 (params a).2.2.1 (params a).2.2.2).toAffine.Point,
      ∀ C, Represents P C → ∃ g : G ℚ_[p], g • B = C at H
  rw [he] at H
  obtain ⟨P,hP⟩ := H
  obtain ⟨Q,rfl⟩ := (scalePoint_bijective (a:=a 0) (b:=a 1) (r:=a 2) (s:=a 3)
    (by norm_num : (4:ℚ_[p]) ≠ 0)).2 P
  obtain ⟨C,hi,_,hC⟩ := all_at_four (ha 0) (ha 1) (ha 2) (ha 3) Q
  obtain ⟨g,hg⟩ := hP C hC
  exact ⟨g,by rw [hg];exact hi⟩

theorem integral_near (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ᶠ b in 𝓝 a, ∀ i, ‖b i‖ ≤ 1 := by
  have h : IsOpen (Metric.closedBall (0 : Y ℚ_[p]) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  simp only [Metric.closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one] at h
  exact h.eventually_mem ha

end TwoMarked.SectionAtlas

#print axioms TwoMarked.SectionAtlas.padic_bound
#print axioms TwoMarked.SectionAtlas.real_bound_near
