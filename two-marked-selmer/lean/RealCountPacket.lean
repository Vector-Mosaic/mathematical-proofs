import RealCountLifts
import RealCountUnfold
import CovolumePacket
import QuarticGapInvariant

/-! # Mass of the real cutoff on one regular orbit -/
open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.Elementwise ENNReal
noncomputable section
namespace TwoMarked.RealCount

open Orbit QuarticGap Covolume

def packetAction (B : Mat ℝ) (x : Packet) : Mat ℝ := packetPoint x • B

lemma packetAction_equivariant (B : Mat ℝ) (g : G' ℤ) (x : Packet) :
    packetAction B (g • x) = g • packetAction B x := by
  rw [packetAction, packet_smul, mul_smul]
  rfl

lemma continuous_on_component (B : Mat ℝ) (u : Signs) :
    Continuous (fun y : Four ℝ => packetAction B (u,y)) := by
  have h (i : Fin 4) : Continuous
      (fun y : Four ℝ => (packetPoint (u,y)).val i) := by
    change Continuous (fun y : Four ℝ =>
      (realCast (step u)).val i * (y i).val)
    exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  have hp (i j : Fin 4) : Continuous (fun y : Four ℝ =>
      pair ((packetPoint (u,y)).val i) ((packetPoint (u,y)).val j)) := by
    apply continuous_matrix
    intro r c
    simp only [pair,Matrix.of_apply]
    exact (((h i).matrix_elem _ _)).mul (((h j).matrix_elem _ _))
  exact ((hp 0 1).mul continuous_const).mul (hp 2 3).matrix_transpose

lemma measurable_packetAction (B : Mat ℝ) : Measurable (packetAction B) :=
  measurable_from_prod_countable_right fun u => (continuous_on_component B u).measurable

lemma regular_packet (B : Mat ℝ) (hreg : ∀ i, disc (quarticOf B i) ≠ 0) (x : Packet) :
    ∀ i, disc (quarticOf (packetAction B x) i) ≠ 0 := by
  intro i
  have h := (transforms_quarticOf (packetPoint x).val B (packetPoint x).property i).disc_eq
    ((packetPoint x).isUnit_det i).ne_zero
  exact h ▸ hreg i

def cutoff (U : Set (Mat ℝ)) (n : ℕ) : Set (Mat ℝ) := {Y | Y ∈ U ∧ ‖Y‖ ≤ (n : ℝ)}

/-- On each regular orbit in U the weighted mass of the exhausting boxes
tends to the full signed-packet covolume. -/
theorem tendsto_packet_mass (B : Mat ℝ) (hreg : ∀ i, disc (quarticOf B i) ≠ 0)
    (U : Set (Mat ℝ)) (hU : ∀ x, packetAction B x ∈ U) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (weight (G' ℤ) (cutoff U n)
      (packetAction B x)) ∂packetHaar) atTop (𝓝 (ENNReal.ofReal groupReal)) := by
  rw [← packet_mass]
  apply tendsto_orbit_integral (G' ℤ) packet_fundamental _ (packetAction_equivariant B)
  · intro n
    have he : packetAction B ⁻¹' cutoff U n = {x | ‖packetAction B x‖ ≤ (n : ℝ)} := by
      ext x
      simp [cutoff,hU]
    rw [he]
    have hm : Measurable (fun x => ‖packetAction B x‖) :=
      measurable_from_prod_countable_right fun u => (continuous_on_component B u).norm.measurable
    exact measurableSet_le hm measurable_const
  · intro n x
    exact regular_hits_finite (regular_packet B hreg x) n (fun _ hy => hy.2)
  · intro n m h y hy
    exact ⟨hy.1,hy.2.trans (by exact_mod_cast h)⟩
  · intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖packetAction B x‖
    exact ⟨n,hU x,hn.le⟩

end TwoMarked.RealCount

