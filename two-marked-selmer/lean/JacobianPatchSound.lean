import JacobianPatchCount
import JacobianPatchWeight
import JacobianPatchMass
import RealUnfoldNull

/-! # The local atlas satisfies the integral comparison hypotheses -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)

theorem sound {r : ℝ} (hc : d.Ratio r) :
    d.atlas.Sound d.η (PadicBox.μ p Slots) d.weight
      ((padicNorm p (48 * 4^8) : ℝ) * Covolume.groupLocal p) (padicNorm p 2 : ℝ) r where
  label_meas := d.label_meas
  tensor_meas i := (d.charts i).1
  epos := d.epos
  mpos := d.mpos
  wmeas := finiteWeight_measurable _ d.clopen_mask
  disj := Eventually.of_forall d.unique
  wt := by
    filter_upwards [Exceptional.padic_tensors p] with w hw
    exact ⟨fun i => d.weight_cell (u := d.number i),d.weight_off hw⟩
  charts i := (d.charts i).2
  doubling := by
    unfold η
    filter_upwards [ae_restrict_mem d.clopen.isClosed.measurableSet,
      ae_restrict_of_ae (Exceptional.padic_labels p)] with x hx hg
    exact d.doubling hc hx hg

instance finite : IsFiniteMeasure d.η := by unfold η; infer_instance

theorem mass : d.η.real univ = (PadicBox.μ p (Fin 4)).real d.L := by
  rw [η,measureReal_restrict_apply MeasurableSet.univ,univ_inter]

end Sieve
end TwoMarked.Jacobian.FinitePlace
#print axioms TwoMarked.Jacobian.FinitePlace.Sieve.sound
