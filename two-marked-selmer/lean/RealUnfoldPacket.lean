import RealCountPacket
import CovolumeNormalize

/-! # The regular real orbit mass under a simultaneous exhaustion

The weights of individual tensors can decrease. Their orbit integrals
increase, since a transporter has been counted as soon as its orbit meets
the current box. This gives a monotone limit before integration in labels. -/
noncomputable section
open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal Matrix.Norms.Elementwise Classical
namespace TwoMarked.RealUnfold
open Orbit QuarticGap Covolume RealCount

abbrev Tensor := Mat ℝ
abbrev Labels := Fin 4 → ℝ
local instance : SecondCountableTopology (Mat ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℝ))
local instance : OpensMeasurableSpace (Mat ℝ) :=
  inferInstanceAs (OpensMeasurableSpace (Fin 4 → Fin 4 → ℝ))

def Smooth (B : Tensor) : Prop := ∀ i, disc (quarticOf B i) ≠ 0

def w (U : Set Tensor) (n : ℕ) (B : Tensor) : ℝ≥0∞ :=
  ENNReal.ofReal (weight (G' ℤ) (cutoff U n) B)

def mass (U : Set Tensor) (B : Tensor) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, w U n (packetAction B x) ∂packetHaar

theorem mass_eq {U : Set Tensor} {B : Tensor}
    (hreg : Smooth B) (hU : ∀ x, packetAction B x ∈ U) (n : ℕ) :
    mass U B n = packetHaar (reach (G' ℤ) (packetAction B ⁻¹' cutoff U n) ∩ packetDomain) := by
  have ha : MeasurableSet (packetAction B ⁻¹' cutoff U n) := by
    have he : packetAction B ⁻¹' cutoff U n = {x | ‖packetAction B x‖ ≤ (n : ℝ)} := by
      ext x
      simp [cutoff,hU]
    rw [he]
    have hm : Measurable (fun x => ‖packetAction B x‖) :=
      measurable_from_prod_countable_right fun u => (continuous_on_component B u).norm.measurable
    exact measurableSet_le hm measurable_const
  have hh (x) : hits (G' ℤ) (packetAction B ⁻¹' cutoff U n) x =
      hits (G' ℤ) (cutoff U n) (packetAction B x) := by
    ext g
    simp [hits,packetAction_equivariant]
  have ht (x) : (hits (G' ℤ) (packetAction B ⁻¹' cutoff U n) x).Finite := by
    rw [hh]
    exact regular_hits_finite (regular_packet B hreg x) n (fun _ hy => hy.2)
  rw [← weight_mass (G' ℤ) packet_fundamental ha ht]
  apply lintegral_congr
  intro x
  rw [w,weight,weight,hh]
  by_cases h : packetAction B x ∈ cutoff U n <;> simp [h]

theorem mass_mono {U : Set Tensor} {B : Tensor}
    (hreg : Smooth B) (hU : ∀ x, packetAction B x ∈ U) :
    Monotone (mass U B) := by
  intro n m h
  rw [mass_eq hreg hU,mass_eq hreg hU]
  apply measure_mono
  rintro x ⟨⟨g,hg⟩,hx⟩
  exact ⟨⟨g,hg.1,hg.2.trans (by exact_mod_cast h)⟩,hx⟩

theorem mass_iSup {U : Set Tensor} {B : Tensor}
    (hreg : Smooth B) (hU : ∀ x, packetAction B x ∈ U) :
    (⨆ n, mass U B n) = ENNReal.ofReal groupReal :=
  tendsto_nhds_unique (tendsto_atTop_iSup (mass_mono hreg hU))
    (tendsto_packet_mass B hreg U hU)

scoped instance : SigmaFinite packetHaar := by unfold packetHaar; infer_instance

theorem continuous_action (g : G' ℝ) : Continuous fun B : Tensor => g • B :=
  (continuous_const.mul continuous_id).mul continuous_const

scoped instance : MeasurableConstSMul (G' ℤ) Tensor :=
  ⟨fun g => (continuous_action (realCast g)).measurable⟩

theorem measurable_w {U : Set Tensor} (hm : MeasurableSet U)
    (hs : ∀ B ∈ U, Smooth B) (n : ℕ) : Measurable (w U n) := by
  apply Measurable.ennreal_ofReal
  refine measurable_weight (G' ℤ) (A := cutoff U n)
    (hm.inter (isClosed_le (show Continuous (fun B : Tensor => ‖B‖) from continuous_id.norm)
      continuous_const).measurableSet) ?_
  intro B
  rcases (hits (G' ℤ) (cutoff U n) B).eq_empty_or_nonempty with h|⟨g,hg⟩
  · rw [h]
    exact finite_empty
  apply regular_hits_finite (A := cutoff U n) _ n (fun _ hy => hy.2)
  intro i
  rw [(transforms_quarticOf (realCast g).val B (realCast g).property i).disc_eq
    ((realCast g).isUnit_det i).ne_zero]
  exact hs _ hg.1 i

theorem measurable_mass {U : Set Tensor} (hm : MeasurableSet U)
    (hs : ∀ B ∈ U, Smooth B) (n : ℕ) : Measurable (fun B => mass U B n) :=
  Measurable.lintegral_prod_right (f := fun B x => w U n (packetAction B x))
    ((measurable_w hm hs n).comp (measurable_uncurry_of_continuous_of_measurable
    (u := packetAction) (fun x => continuous_action (packetPoint x))
      measurable_packetAction))

end TwoMarked.RealUnfold
