import TransferenceHeight

/-! # The common height scale of the power savings

All estimates are upper bounds on masses. Writing H = N^(1/12), we say
a sequence saves a power when it is eventually bounded by C H^(-δ)
with C and δ positive and independent of N. -/

noncomputable section
namespace TwoMarked.Power
open Filter Topology

def Saves (f : ℕ → ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, f N ≤ C * Flags.size N ^ (-δ)

variable {f g : ℕ → ℝ}

theorem Saves.mono (hg : Saves g) (h : ∀ᶠ N in atTop, f N ≤ g N) : Saves f := by
  obtain ⟨δ,C,hd,hc,hg⟩ := hg
  refine ⟨δ,C,hd,hc,?_⟩
  filter_upwards [h,hg] with N h₁ h₂ using h₁.trans h₂

theorem Saves.add (hf : Saves f) (hg : Saves g) :
    Saves (fun N => f N + g N) := by
  obtain ⟨d,C,hd,hc,hf⟩ := hf
  obtain ⟨e,D,he,hD,hg⟩ := hg
  refine ⟨min d e,C+D,lt_min hd he,add_pos hc hD,?_⟩
  filter_upwards [hf,hg,Flags.size_tends.eventually (eventually_ge_atTop 1)] with N h₁ h₂ hN
  rw [add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) hc.le))
    (h₂.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right _ _))) hD.le))

theorem Saves.const_mul (hf : Saves f) {c : ℝ} (hc : 0 < c) :
    Saves (fun N => c * f N) := by
  obtain ⟨d,C,hd,hC,hs⟩ := hf
  refine ⟨d,c*C,hd,mul_pos hc hC,?_⟩
  filter_upwards [hs] with N hn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hc.le

theorem Saves.limit (hf : Saves f) (hn : ∀ᶠ N in atTop, 0 ≤ f N) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨d,C,hd,_,h⟩ := hf
  have ht := ((tendsto_rpow_neg_atTop hd).comp Flags.size_tends).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' hn h ht

end TwoMarked.Power
