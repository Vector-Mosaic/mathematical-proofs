import FieldSelmer
import PackingTransfer

/-! # Absorbing the exceptional primes into an arbitrarily small power
of the integer height cutoff N. The estimate holds simultaneously for
every cubic field containing a root of the completed cubic. -/

noncomputable section
namespace TwoMarked.FieldSelmer

theorem label_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ x ∈ below Set.univ N, ¬ UpperBound.Reducible x →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ z : K, UpperBound.cubic x z = 0 →
          (16 + (Selmer.order x : ℝ)) ≤ C * (N : ℝ)^ε * (h₂ K : ℝ) := by
  obtain ⟨C,hC,h⟩ := ClassBound.exceptional_growth hε
  refine ⟨17 * C * (2:ℝ)^ε, by positivity, ?_⟩
  intro N x hx hn K instF instN hd z hz
  have hΔ := (mem_below.mp hx).2.2
  have hs : 1 ≤ Selmer.order x := Selmer.order_pos hΔ
  let n := 2 * (model x).Δ.natAbs
  have hn' : 0 < n := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
  have hl : n ≤ 7494*N^12 := by
    have he := delta_upper (H := N) (x := x) (mem_height.mpr
      ⟨(mem_below.mp hx).2.1.trans (Nat.le_self_pow (by decide) _),hΔ⟩)
    unfold n
    omega
  have hN : 0 < N := Nat.pos_of_ne_zero fun he => by norm_num [he] at hl; omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl' : (n : ℝ) ≤ 992*(2*(N:ℝ))^12 := by
    have he : (n:ℝ) ≤ 7494*(N:ℝ)^12 := by exact_mod_cast hl
    rw [mul_pow]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 12]

  have he := h _ _ (by linarith) hn' hl'
  have hpoint : (Selmer.order x:ℝ) ≤
      (2:ℝ)^(3*(1+n.primeFactors.card)) * (h₂ K:ℝ) := by
    exact_mod_cast label_bound K hd hn hΔ z hz
  calc
    _ ≤ 17 * (Selmer.order x:ℝ) := by
      have : (1:ℝ) ≤ Selmer.order x := by exact_mod_cast hs
      linarith
    _ ≤ 17 * ((C * (2*(N:ℝ))^ε) * (h₂ K:ℝ)) :=
      mul_le_mul_of_nonneg_left (hpoint.trans
        (mul_le_mul_of_nonneg_right he (by positivity))) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.label_weight
