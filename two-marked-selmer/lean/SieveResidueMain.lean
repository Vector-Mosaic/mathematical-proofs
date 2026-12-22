import MaskWindow
import Exhaust
import RealCountOrbits

/-! A common main-body convention for the local and the remainder estimates. -/
noncomputable section
namespace TwoMarked.Mask
open Orbit Glue RealCount

def mainBody (B : Item → Mat ℤ) (x : Label) (o : IntegralOrbit) : ℝ :=
  if coef (B ⟨x,o⟩) ∅ ≠ 0 then 1 else 0

theorem mainBody_bounds (B : Item → Mat ℤ) (x : Label) (o : IntegralOrbit) :
    0 ≤ mainBody B x o ∧ mainBody B x o ≤ 1 := by
  unfold mainBody
  split <;> simp

open Filter Topology Finset Exhaust

/-- Any one congruence class, with the exact integer height parameter. -/
theorem normalized_size {m : ℕ} [NeZero m] (u : Coverage.Quad m) :
    Tendsto (fun N => ((unitFamily u N).card : ℝ) / (N:ℝ)^(2/3:ℝ))
      atTop (𝓝 (1 / (m:ℝ)^4 * 12)) := by
  have ht := (Frequency.tendsto_residue m u).mul Frequency.tendsto_denominator
  apply ht.congr'
  filter_upwards [(tendsto_order.mp Frequency.tendsto_denominator).1 0 (by norm_num)] with N hn
  have ht' : ((below Set.univ N).card : ℝ) ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hn
    exact lt_irrefl _ hn
  simp only [unitFamily, filter_cut, mem_singleton, ← mul_div_assoc, div_mul_cancel₀ _ ht']

end TwoMarked.Mask
