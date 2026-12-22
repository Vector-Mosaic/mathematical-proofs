import RepulsionPartition
import PackingGrowth
import PackingPrimitive

/-! # The partition has subpolynomial cost

Both the real and the finite colours are counted uniformly, without
restricting the number of bad primes or the minimality of the model. -/

noncomputable section
namespace TwoMarked.Repulsion
open Component Real Filter

private lemma real_colour_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∃ N : ℕ, H ≤ 2^N ∧
      300000*((N:ℝ)+1)^3 ≤ C*H^ε := by
  have hr : 1 < (2:ℝ)^ε := one_lt_rpow (by norm_num) hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 3 hr).eventually_lt_const one_pos)
  let C := max 1 ((T:ℝ)^3)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hh (m : ℕ) : (m:ℝ)^3 ≤ C*((2:ℝ)^ε)^m := by
    rcases le_total T m with hm | hm
    · have h := (div_lt_one (by positivity)).mp (hT m hm)
      exact h.le.trans (le_mul_of_one_le_left (by positivity) hc)
    · exact ((pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) 3).trans
        (le_max_right _ _)).trans (le_mul_of_one_le_right hc'.le (one_le_pow₀ hr.le))
  refine ⟨2400000*C*(2:ℝ)^ε,by positivity,?_⟩
  intro H hH
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ)<2)
  refine ⟨m+1,hm'.le,?_⟩
  have hp := zero_lt_one.trans_le hH
  calc
    _ ≤ 300000*(2*((m+1:ℕ):ℝ))^3 := by gcongr; push_cast; linarith
    _ = 2400000*((m+1:ℕ):ℝ)^3 := by ring
    _ ≤ 2400000 * (C*((2:ℝ)^ε)^(m+1)) := by gcongr; exact hh _
    _ = 2400000*C*2^ε*((2:ℝ)^m)^ε := by
      rw [pow_succ,←rpow_mul_natCast (by norm_num),mul_comm ε,rpow_natCast_mul (by norm_num)]
      ring
    _ ≤ _ := by gcongr

private lemma divisor_colour_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (d : ℕ), 1 ≤ H → 0 < d → (d:ℝ) ≤ 992*H^12 →
      (d.divisors.card:ℝ)^7 ≤ C*H^ε := by
  obtain ⟨D,hD,hd⟩ := Packing.divisor_growth 7 (show 0 < ε/12 by positivity)
  refine ⟨D*992^(ε/12),by positivity,?_⟩
  intro H d hH hdp hsize
  have hp := zero_lt_one.trans_le hH
  calc
    _ ≤ D*(d:ℝ)^(ε/12) := hd d hdp
    _ ≤ D*(992*H^12)^(ε/12) := by gcongr
    _ = _ := by
      rw [mul_rpow (by norm_num) (by positivity),← rpow_natCast_mul hp.le,
        show (↑(12:ℕ):ℝ) * (ε/12) = ε by push_cast; ring]
      ring

theorem partition_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ), 1 ≤ H → |(A:ℝ)| ≤ H^4 →
      |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 → ∃ N : ℕ, H ≤ 2^N ∧
        (Fintype.card (Color (short A B).Δ.natAbs N) : ℝ) ≤ C * H^ε := by
  obtain ⟨C,hC,hdiv⟩ := divisor_colour_growth (half_pos hε)
  obtain ⟨D,hD,hreal⟩ := real_colour_growth (half_pos hε)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro H A B hH ha hb hd
  obtain ⟨N,hn,hn'⟩ := hreal H hH
  have hp := zero_lt_one.trans_le hH
  have hsize := ClassBound.short_disc_size hH ha hb
  rw [Nat.cast_mul,Nat.cast_ofNat] at hsize
  have hd' := hdiv H _ hH (Int.natAbs_pos.mpr hd) (by linarith)
  refine ⟨N,hn,?_⟩
  calc
    _ ≤ ((short A B).Δ.natAbs.divisors.card:ℝ)^7 * (300000*((N:ℝ)+1)^3) := by
      exact_mod_cast color_card (short A B).Δ.natAbs N
    _ ≤ C*H^(ε/2) * (D*H^(ε/2)) := by gcongr
    _ = _ := by
      rw [show H^ε = H^(ε/2)*H^(ε/2) by rw [←rpow_add hp]; congr 1; ring]
      ring

end TwoMarked.Repulsion
