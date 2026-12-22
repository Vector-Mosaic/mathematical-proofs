import JacobianPadicPatch

/-! # The finite-place charts, with the label measure restricted to the cylinder -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)

theorem entries {u : d.D.Piece} {a : Y ℚ_[p]} (ha : a ∈ d.region u) (j : Fin 4) :
    ‖a j‖ ≤ 1 := by
  obtain ⟨x,_,rfl⟩ := ha.2.1
  exact (x j).norm_le_one

theorem charts (i : ℕ) :
    MeasurableSet (d.atlas.tensors i) ∧
      (PadicBox.μ p Idx).real (d.atlas.tensors i) * (d.atlas.e i : ℝ) =
        ((padicNorm p (48 * 4^8) : ℝ) * Covolume.groupLocal p) * (d.atlas.m i : ℝ) *
          d.η.real (d.atlas.labels i) := by
  let u := d.number i
  have hu : ∀ a ∈ d.region u, (d.D.patch u.1).At a :=
    fun _ ha => d.h.sound _ _ ha.1
  obtain ⟨ht,he⟩ := Packet.charts (i := u.2) hu (d.region_clopen _).isClosed.measurableSet
    (fun _ ha => d.entries ha) (d.h.epos u.1) (d.chosen u).choose_spec.1
    (fun _ ha => d.eq_choices ha)
  refine ⟨(PadicVolume.permuted_measurable p pos) ht,?_⟩
  rw [η,measureReal_restrict_apply (d.label_meas i),inter_eq_left.mpr (d.label_sub i)]
  exact he

end Sieve
end TwoMarked.Jacobian.FinitePlace
