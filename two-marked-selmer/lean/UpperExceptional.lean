import UpperCubic
import Selmer

/-! # Negligible Selmer mass of both exceptional sets

The arithmetic steps used at this stage are restricted square-class
coding for a rational 2-torsion point and a pointwise estimate in terms
of a monic integral cubic presenting the 2-division field of a root. -/

noncomputable section
open scoped Classical
open Finset Filter Topology
namespace TwoMarked.UpperBound

/-- A sign and one parity per possible ramified finite prime. -/
abbrev SquareCode (n : ℕ) := Fin 2 × (↥n.primeFactors → Fin 2)

def SquareInput : Prop :=
  ∀ x, (model x).Δ ≠ 0 → Reducible x →
    let n := 2 * (model x).Δ.natAbs
    Nonempty (Selmer.Sel₂ x ↪ SquareCode n × SquareCode n)

/-- Only the single exponent ε = 1/1000 is needed. -/
def CubicInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ x ∈ family H, ¬ Reducible x →
    ∀ P : Cubic ℤ, Presents x P →
      (Selmer.order x : ℝ) ≤
        C * (H : ℝ)^(0.001 : ℝ) * (P.discr.natAbs : ℝ)^(0.2785 : ℝ)

theorem square_card {x : Label} (hs : SquareInput)
    (hΔ : (model x).Δ ≠ 0) (hr : Reducible x) :
    Selmer.order x ≤ 4 * 4^(2*(model x).Δ.natAbs).primeFactors.card := by
  obtain ⟨e⟩ := hs x hΔ hr
  have h := Nat.card_le_card_of_injective _ e.injective
  unfold Selmer.order
  apply h.trans
  simp only [SquareCode, Nat.card_prod, Nat.card_fun, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [mul_mul_mul_comm, ← mul_pow]
  exact le_rfl

/-- Control the large primes by their product and count the small ones
trivially. The cutoff is arbitrary, independent of the height. -/
theorem primes_bound {n T : ℕ} (hn : 0 < n) (hT : 4^24 ≤ T) :
    (4 : ℝ)^n.primeFactors.card ≤ (4 : ℝ)^T * (n : ℝ)^(1/24 : ℝ) := by
  let s := n.primeFactors.filter (· < T)
  let t := n.primeFactors.filter (fun p => ¬p < T)
  have hs : s.card ≤ T := by
    rw [← card_range T]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have ht : (4^24)^t.card ≤ n := by
    rw [← prod_const]
    apply le_trans (prod_le_prod (g := fun p => p) ?_)
    · exact Nat.le_of_dvd hn ((prod_dvd_prod_of_subset t n.primeFactors id
        (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n))
    · intro p hp
      exact hT.trans (le_of_not_gt (mem_filter.mp hp).2)
  have hrt : (4 : ℝ)^t.card ≤ (n : ℝ)^(1/24 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 24) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity), ← pow_mul, mul_comm t.card,
      pow_mul, show (1/24 : ℝ)*↑(24 : ℕ) = 1 by norm_num, Real.rpow_one]
    exact_mod_cast ht
  have he : s.card + t.card = n.primeFactors.card := card_filter_add_card_filter_not _
  rw [← he, pow_add]
  gcongr
  norm_num

theorem reducible_weight (hs : SquareInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ x ∈ family H, Reducible x →
      (Selmer.order x : ℝ) ≤ C * (H : ℝ)^(1/2 : ℝ) := by
  obtain ⟨T,hT⟩ : ∃ T : ℕ, 4^24 ≤ T := ⟨_,le_rfl⟩
  refine ⟨4*4^T*(7494 : ℝ)^(1/24 : ℝ), by positivity, fun H _ x hx hr => ?_⟩
  have hΔ := (mem_height.mp hx).2
  let n := 2*(model x).Δ.natAbs
  have hn : 0 < n := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
  have hraw : n ≤ 7494 * H^12 := by unfold n; have := delta_upper hx; omega
  calc
    _ ≤ 4*(4 : ℝ)^n.primeFactors.card := by exact_mod_cast square_card hs hΔ hr
    _ ≤ 4*(4^T * (n : ℝ)^(1/24 : ℝ)) := by gcongr; exact primes_bound hn hT
    _ ≤ 4*(4^T * (7494 * (H : ℝ)^12)^(1/24 : ℝ)) := by
      gcongr
      exact_mod_cast hraw
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity),
        show (↑(12 : ℕ) : ℝ) * (1/24) = 1/2 by norm_num]
      ring

theorem repeated_weight (hc : CubicInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ x ∈ family H, Repeated x ∧ ¬ Reducible x →
      (Selmer.order x : ℝ) ≤ C * (H : ℝ)^(1.672 : ℝ) := by
  obtain ⟨C,hC,hc⟩ := hc
  refine ⟨C * (cubicConstant : ℝ)^(0.2785 : ℝ), by positivity, fun H hH x hx hr => ?_⟩
  have hraw : x ∈ Frequency.raw H := by
    obtain ⟨ha,hb,h₁,h₂,h₃,_⟩ := mem_family.mp hx
    exact Frequency.mem_raw.mpr ⟨ha,hb,h₁,h₂,h₃⟩
  obtain ⟨P,hp,hD⟩ := repeated_small_cubic hraw hr.1 hr.2
  apply (hc H hH x hx hr.2 P hp).trans
  calc
    _ ≤ C * (H : ℝ)^(0.001 : ℝ) * ((cubicConstant : ℝ)*(H : ℝ)^6)^(0.2785 : ℝ) := by
      gcongr
      exact_mod_cast hD
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
        show (1.672 : ℝ) = 0.001 + ↑(6 : ℕ)*0.2785 by norm_num,
        Real.rpow_add (by positivity)]
      ring

def contribution (p : Label → Prop) (x : Label) : ℝ :=
  if p x then (Selmer.order x : ℝ) else 0

theorem contribution_zero (p : Label → Prop) (k D : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hk : (k : ℝ) + e < 8)
    (hcount : ∀ {F : Finset Label} {H : ℕ}, F ⊆ Frequency.raw H → 1 ≤ H →
      (F.filter p).card ≤ D * H^k)
    (hweight : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 1 ≤ H → ∀ x ∈ family H, p x →
      (Selmer.order x : ℝ) ≤ C * (H : ℝ)^e) :
    Tendsto (fun N => avg (below Set.univ N) (contribution p)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hweight⟩ := hweight
  let F := below Set.univ
  let h := Nat.nthRoot 12
  let E := (k : ℝ)+e
  have hE : 0 ≤ E := by unfold E; positivity
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hk)).comp
    (tendsto_natCast_atTop_atTop.comp Frequency.root_atTop)).const_mul
    ((D : ℝ)*C*2^E)
  rw [mul_zero] at ht
  have hsum : Tendsto (fun N => (∑ x ∈ F N, contribution p x) / (h N : ℝ)^8)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · refine Eventually.of_forall fun N => div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
      unfold contribution
      split <;> positivity
    filter_upwards [Frequency.root_atTop.eventually (eventually_gt_atTop 0)] with N hN
    let H := h N + 1
    have hh : 0 < h N := hN
    have hH : 1 ≤ H := by unfold H; omega
    have hsub : F N ⊆ family H := by
      intro x hx
      obtain ⟨_,hu,hd⟩ := mem_below.mp hx
      exact mem_height.mpr ⟨hu.trans (Nat.lt_pow_nthRoot_add_one (by decide) N).le, hd⟩
    have hb : (F N |>.filter p).card ≤ D * H^k := hcount (Frequency.below_subset_raw N) hH
    have hsum_le : ∑ x ∈ F N, contribution p x ≤ (D : ℝ)*(H : ℝ)^k * (C*(H : ℝ)^e) := by
      unfold contribution
      rw [← sum_filter]
      apply le_trans (sum_le_card_nsmul _ _ (C*(H : ℝ)^e) ?_)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
      intro x hx
      exact hweight _ hH x (hsub (mem_filter.mp hx).1) (mem_filter.mp hx).2
    have hv : (H : ℝ) ≤ 2*(h N : ℝ) := by exact_mod_cast (show H ≤ 2*h N by unfold H; omega)
    apply (div_le_div_of_nonneg_right hsum_le (by positivity)).trans
    change _ ≤ D*C*2^E * (h N : ℝ)^(-(8-E))
    rw [neg_sub, Real.rpow_sub (by positivity), show (h N : ℝ)^(8 : ℝ) = (h N : ℝ)^8 by norm_cast]
    calc
      _ = (D*C*(H : ℝ)^E)/(h N : ℝ)^8 := by
        rw [show E = (k : ℝ)+e by rfl, Real.rpow_add (by positivity), Real.rpow_natCast]
        ring
      _ ≤ (D*C*(2*(h N : ℝ))^E)/(h N : ℝ)^8 := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hh := hsum.div Frequency.tendsto_volume (by norm_num)
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [Frequency.root_atTop.eventually (eventually_gt_atTop 0)] with N hN
  exact div_div_div_cancel_right₀ (show (h N : ℝ)^8 ≠ 0 by unfold h; positivity) _ _

theorem reducible_zero (hs : SquareInput) :
    Tendsto (fun N => avg (below Set.univ N) (contribution Reducible)) atTop (𝓝 0) :=
  contribution_zero _ 7 3510 (1/2) (by norm_num) (by norm_num) reducible_count (reducible_weight hs)

theorem repeated_zero (hc : CubicInput) :
    Tendsto (fun N => avg (below Set.univ N) (contribution (fun x => Repeated x ∧ ¬ Reducible x)))
      atTop (𝓝 0) := by
  apply contribution_zero _ 6 81 1.672 (by norm_num) (by norm_num) _ (repeated_weight hc)
  intro F H hs hH
  apply le_trans _ (repeated_count hs hH)
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1,hx.2.1⟩

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.reducible_zero
#print axioms TwoMarked.UpperBound.repeated_zero
