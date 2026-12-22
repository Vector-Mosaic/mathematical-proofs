import IncidenceShiftTests
import TransferencePencilTotal

/-! # Integral support for the shifted case -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section
namespace Shift

def piece (s : Step) (r : ℝ) : Finset Tensor :=
  (cube 16 ⌊r⌋₊).filter fun B => genuine (blocks s B)

def exceptional (r : ℝ) : Finset Tensor :=
  surfaceBox ⌊r⌋₊ ∪ univ.biUnion (fun s => piece s r)

theorem exceptional_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ((exceptional r).card:ℝ) ≤ C * r^10 * r^((1:ℝ)/35976) := by
  let ε : ℝ := 1/35976
  obtain ⟨C,hC,h⟩ := Pencil.defect_count (show 0 < ε by unfold ε; norm_num)
  let K := (Fintype.card Step:ℝ) * C * (4:ℝ)^(10+ε)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨559872+K,by linarith,?_⟩
  intro r hr
  have hr' : 0 < r := by linarith
  have hp (s : Step) : ((piece s r).card:ℝ) ≤ C * (4*r)^(10+ε) := by
    rw [← card_image_of_injective _ (blocks_inj s)]
    apply h _ (by linarith)
    intro x hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hg⟩ := mem_filter.mp hB
    obtain ⟨h₀,h₁,h₂,h₃⟩ := blocks_bound s (boxsize hr'.le hb)
    exact ⟨h₀,h₁,h₂,h₃,hg⟩
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add,add_mul,add_mul]
  apply add_le_add
  · apply (surface_real hr).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 7 ≤ 10))
      (by norm_num : (0:ℝ) ≤ 559872)).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hr (by norm_num)))
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun s _ => hp s)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,Real.mul_rpow (by norm_num) hr'.le,
    Real.rpow_add hr',show r^(10:ℝ) = r^(10:ℕ) by norm_num]
  unfold K ε
  ring

end Shift
end
end TwoMarked.Incidence.Chart
