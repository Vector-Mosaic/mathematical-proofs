import RealCountRegion
import RealCountBoundary
import LocalLiftRegular
import MaskAction

/-! # Riemann limits on the regular real soluble orbit window -/
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace TwoMarked.RealCount

open Orbit QuarticGap LocalLift Comparison.Tensor Covolume

def face (i : Fin 5) (B : Mat ℝ) : ℝ :=
  let x := readLabel B
  |![x 0, x 1, x 2, x 3, x 2 + x 3] i|

def degree (i : Fin 5) : ℕ := ![2,6,4,4,4] i

theorem face_continuous (i : Fin 5) : Continuous (face i) := by
  have h (j : Fin 4) := (continuous_apply j).comp (readLabel_continuous (K := ℝ))
  fin_cases i
  · exact (h 0).abs
  · exact (h 1).abs
  · exact (h 2).abs
  · exact (h 3).abs
  · exact ((h 2).add (h 3)).abs

theorem face_scale (i : Fin 5) (c : ℝ) (hc : 0 < c) (B : Mat ℝ) :
    face i (c • B) = c^(degree i) * face i B := by
  have he {a b : ℝ} (n : ℕ) (h : a = c^n*b) : |a| = c^n*|b| := by
    rw [h,abs_mul,abs_pow,abs_of_pos hc]
  unfold face
  fin_cases i <;> apply he <;> simp [degree,readLabel,Mask.label_scale,dilate,Jacobian.labels] <;> ring

theorem labels_iff (B : Mat ℝ) :
    readLabel B ∈ unitLabels ↔ ∀ i, face i B ≤ 1 := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · exact fun h => ⟨h 0,h 1,h 2,h 3,h 4⟩


lemma unitTensors_smul (g : G ℝ) (B : Mat ℝ) : g • B ∈ unitTensors ↔ B ∈ unitTensors := by
  have hd : disc (firstQuartic B) = disc (firstQuartic (g • B)) := disc_smul g B 0
  simp only [unitTensors, Set.mem_ofPred_eq,readLabel,Mask.label_smul,hd,Mask.soluble_smul]

lemma event_stable {f : Mat ℝ → ℝ} {B : Mat ℝ} (hf : Continuous f)
    {t : ℝ} (ht : f B ≠ t) :
    ∀ᶠ Y in 𝓝 B, (f Y ≤ t ↔ f B ≤ t) := by
  rcases ht.lt_or_gt with h1|h1
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h1] with y hy
    exact iff_of_true hy.le h1.le
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h1] with y hy
    exact iff_of_false hy.not_ge h1.not_ge

lemma stable_unit {B : Mat ℝ} (h : disc (firstQuartic B) ≠ 0)
    (hf : ∀ i, face i B ≠ 1) :
    ∀ᶠ Y in 𝓝 B, (Y ∈ unitTensors ↔ B ∈ unitTensors) := by
  have hD : ∀ᶠ Y in 𝓝 B, disc (firstQuartic Y) ≠ 0 :=
    continuous_firstQuartic.disc.continuousAt.eventually_ne h
  have he := eventually_all.mpr (fun i => event_stable (face_continuous i) (hf i))
  filter_upwards [he,hD,RealPlace.real_soluble_eventually h] with Y hY hy hs
  simp only [unitTensors,Set.mem_ofPred_eq,labels_iff,ne_eq,h,hy,←RealPlace.real_soluble_iff,
    hs,hY]

lemma ae_faces : ∀ᵐ z : GridPoint, ∀ i, face i (unflatten z) ≠ 1 := by
  apply ae_all_iff.mpr
  intro i
  exact ae_avoid_level volume ((face_continuous i).comp continuous_unflatten)
    (show degree i ≠ 0 by revert i; decide)
    (fun c hc z => face_scale i c hc (unflatten z)) one_ne_zero

lemma continuous_real_shift (g : G' ℤ) : Continuous (fun B : Mat ℝ => g • B) := by
  let M := realLift g.val
  exact ((continuous_const (y:=pair (M 0) (M 1))).matrix_mul continuous_id).matrix_mul
    (continuous_const (y:=(pair (M 2) (M 3)).transpose))

lemma ae_exterior (n : ℕ) (hn : n ≠ 0) :
    ∀ᵐ z : GridPoint, ∀ g : G' ℤ, ‖g • unflatten z‖ ≠ (n : ℝ) := by
  apply ae_all_iff.mpr
  intro g
  refine ae_avoid_level volume ((continuous_real_shift g).comp continuous_unflatten).norm
    (d := 1) (by decide) ?_ (Nat.cast_ne_zero.mpr hn)
  intro c hc z
  have he : unflatten (c • z) = c • unflatten z := rfl
  simp only [Function.comp_apply,he,lift_smul,transform,Matrix.mul_smul,Matrix.smul_mul,
    norm_smul,Real.norm_eq_abs,abs_of_pos hc,pow_one]


theorem ae_gridWeight (n : ℕ) (hn : n ≠ 0) :
    ∀ᵐ z : GridPoint, ContinuousAt (gridWeight n) z := by
  filter_upwards [ae_faces,ae_real_regular,ae_exterior n hn] with z hf hreg he
  have ht : transportFinite (G' ℤ) (cutoff unitTensors n) (unflatten z) :=
    regular_transporters hreg n (fun _ hy => hy.2)
  have hl : ∀ g : G' ℤ, ∀ᶠ Y in 𝓝 (unflatten z),
      g • Y ∈ cutoff unitTensors n ↔ g • unflatten z ∈ cutoff unitTensors n := by
    intro g
    filter_upwards [stable_unit (hreg 0) hf,
      event_stable (continuous_real_shift g).norm (he g)] with Y hY hN
    have hit (B : Mat ℝ) : g • B ∈ unitTensors ↔ B ∈ unitTensors :=
      unitTensors_smul (project (realCast g)) B
    exact and_congr ((hit Y).trans (hY.trans (hit _).symm)) hN
  exact continuousAt_const.mul ((continuous_weight_at (G' ℤ) _ _ ht hl).comp
    (x := z) continuous_unflatten.continuousAt)

theorem tendsto_gridWeight (n : ℕ) (hn : n ≠ 0)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (m : ℕ) [NeZero m]
    (r : (Fin 4 × Fin 4) → ZMod m) :
    Tendsto (fun N => (∑' z : (Fin 4 × Fin 4) → ℤ, gridWeight n
      (fun i => ((m : ℝ) * z i + (r i).val) / R N)) / R N ^ 16)
      atTop (𝓝 ((∫ x, gridWeight n x) / (m : ℝ) ^ 16)) := by
  simpa using tendsto_coset (gridWeight_vanish n) (gridWeight_bound n)
    (ae_gridWeight n hn) R hR m r

end TwoMarked.RealCount


