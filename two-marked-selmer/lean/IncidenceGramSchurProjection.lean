import IncidenceGramSchurBasic

/-! # Rationalizing the shift

The leading minor makes `dot u u * s` integral over ℤ. Thus either this is an
integer or `1,s` are independent over ℚ. In the second case send both `1` and
`s` to one and eliminate `s²` using the leading minor. Both operations preserve
every quadratic relation over ℤ in the *same* shift. -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

variable {u v w : Row}

theorem pairs_cases {lm : ℤ × ℤ} (h : lm ∈ pairs u v w) :
    (∃ n, Root u v w n ∧ lm = (dot u u * n, n ^ 2)) ∨
    lm = (dot u u ^ 2, dot u u * (D0 u v w w - 2 * gamma u v w)) := by
  classical
  unfold pairs at h
  split at h
  next hn =>
    left
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact ⟨_, hn.choose_spec, h⟩
    · refine ⟨_, ?_, h⟩
      have hr := hn.choose_spec
      unfold Root at hr ⊢
      linear_combination hr
  next =>
    exact .inr (Finset.mem_singleton.mp h)

variable {K : Type} [Field K] [CharZero K] {s : K}

private theorem root_of_rational (hs : (dot u u : K) * s ^ 2 + 2 * gamma u v w * s =
    (D0 u v w w : K)) {r : ℚ} (hr : (r : K) = dot u u * s) :
    ∃ n, Root u v w n := by
  have hq : r ^ 2 + 2 * gamma u v w * r = (dot u u : ℚ) * D0 u v w w := by
    apply Rat.cast_injective (α := K)
    push_cast
    rw [hr]
    linear_combination (dot u u : K) * hs
  have hi : IsIntegral ℤ (r + gamma u v w) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [show (r + gamma u v w) ^ 2 =
        ((dot u u * D0 u v w w + gamma u v w ^ 2 : ℤ) : ℚ) by
      push_cast
      linear_combination hq]
    exact isIntegral_intCast _
  have hj := hi.sub (isIntegral_intCast (gamma u v w))
  rw [add_sub_cancel_right] at hj
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hj
  change (n : ℚ) = r at hn
  rw [← hn] at hq
  exact ⟨n, by unfold Root; exact_mod_cast hq⟩

private theorem project_linear (hs : (dot u u : K) * s ^ 2 + 2 * gamma u v w * s =
    (D0 u v w w : K)) (hn : ¬∃ n, Root u v w n) (p q : ℤ)
    (h : (p : K) + q * s = 0) : p + q = 0 := by
  by_cases hq : q = 0
  · simpa [hq] using h
  exfalso
  apply hn
  apply root_of_rational hs (r := -((dot u u : ℚ) * p) / q)
  push_cast
  rw [div_eq_iff (by exact_mod_cast hq : (q : K) ≠ 0)]
  linear_combination -(dot u u : K) * h

/-- A common denominator and a nonzero linear coefficient, for all
relations of degree at most two in `s`. -/
theorem project (ha : dot u u ≠ 0) (hne : s ≠ 0)
    (hs : (dot u u : K) * s ^ 2 + 2 * gamma u v w * s = (D0 u v w w : K)) :
    ∃ lm ∈ pairs u v w, lm.1 ≠ 0 ∧ ∀ p q t : ℤ,
      (p : K) + q * s + t * s ^ 2 = 0 →
      dot u u ^ 2 * p + lm.1 * q + lm.2 * t = 0 := by
  classical
  have ha' : (dot u u : K) ≠ 0 := by exact_mod_cast ha
  unfold pairs
  split
  next hn =>
    let n := hn.choose
    let n' := -2 * gamma u v w - n
    have hr : (n : K) ^ 2 + 2 * gamma u v w * n = (dot u u : K) * D0 u v w w := by
      have h : Root u v w n := hn.choose_spec
      unfold Root at h
      exact_mod_cast h
    have hf : (dot u u * s - n) * (dot u u * s - n') = (0 : K) := by
      dsimp [n']
      push_cast
      linear_combination (dot u u : K) * hs - hr
    have hh : ∃ k : ℤ, (k = n ∨ k = n') ∧ (dot u u : K) * s = k := by
      rcases mul_eq_zero.mp hf with h | h
      · exact ⟨n, .inl rfl, sub_eq_zero.mp h⟩
      · exact ⟨n', .inr rfl, sub_eq_zero.mp h⟩
    obtain ⟨k, hk, he⟩ := hh
    refine ⟨(dot u u * k, k ^ 2), ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl <;> simp [n, n']
    · exact mul_ne_zero ha (fun hz => (mul_ne_zero ha' hne) (he.trans (by simp [hz])))
    · intro p q t h
      apply Int.cast_injective (α := K)
      dsimp
      push_cast
      rw [← he]
      linear_combination (dot u u : K) ^ 2 * h
  next hn =>
    refine ⟨_, Finset.mem_singleton_self _, pow_ne_zero 2 ha, ?_⟩
    intro p q t h
    have hp := project_linear hs hn
      (dot u u ^ 2 * p + dot u u * D0 u v w w * t)
      (dot u u ^ 2 * q - 2 * dot u u * gamma u v w * t) (by
        push_cast
        linear_combination (dot u u : K) ^ 2 * h - (dot u u : K) * (t : K) * hs)
    dsimp
    linear_combination hp

end TwoMarked.Incidence.Gram.Schur
