import BidegreeCells

/-!
# Discrete summation by parts

An integral recurrence handles both the cubic-plus-linear bound
inside a hyperplane and the global quartic bound (by taking C
proportional to the final height). No dyadic rounding is needed.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

variable {A C K T M N : ℕ}

lemma abel_step {k m n : ℕ} (hN : N ≤ A*k+C*k^3)
    (h0 : k = 0 → M = 0)
    (hM : M*k^2 + 4*K*A*k ≤ K*(N + (4*A+2*C*k)*k^2))
    (h : m * (k+1)^2 + K*N ≤ K*n + M*(k+1)^2) :
    m * (k+1)^2 + 4*K*A*(k+1) ≤ K*(n + (4*A+2*C*(k+1))*(k+1)^2) := by
  by_cases hk : k = 0
  · subst k
    simp at h0 hN
    simp [h0,hN] at h ⊢
    nlinarith
  have hb : K*(2*k+1)*N + 4*K*A*k^2*(k+1) ≤
      4*K*A*k*(k+1)^2 + 2*K*C*k^2*(k+1)^2 := by
    calc
      _ ≤ K*(2*k+1)*(A*k+C*k^3) + 4*K*A*k^2*(k+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hN) _
      _ ≤ _ := by
        refine Nat.le.intro (k := K*A*(2*k^2+3*k)+K*C*(3*k^3+2*k^2)) ?_
        ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hk) 2)
  have h₁ := Nat.mul_le_mul_left (k^2) h
  have h₂ := Nat.mul_le_mul_left ((k+1)^2) hM
  linarith only [h₁,h₂,hb]

theorem abel_count {β : Type} {J : ℕ} (S : Finset β) (r f : β → ℕ)
    (hr : ∀ b ∈ S, 1 ≤ r b ∧ r b ≤ T)
    (hf : ∀ b ∈ S, f b * (r b)^2 ≤ K * J)
    (hn : ∀ t ≤ T, J * (S.filter fun b => r b ≤ t).card ≤ A*t + C*t^3) :
    ∑ b ∈ S, f b ≤ K*(4*A+3*C*T) := by
  let F (t : ℕ) := S.filter fun b => r b ≤ t
  have h₀ : F 0 = ∅ := by
    ext b
    simp only [F, mem_filter,notMem_empty, iff_false]
    rintro ⟨hb,h⟩
    have := (hr b hb).1
    omega
  let m (t : ℕ) := ∑ b ∈ F t, f b
  let n (t : ℕ) := J * (F t).card
  have ht (t : ℕ) (hle : t ≤ T) :
      m t*t^2 + 4*K*A*t ≤ K*(n t + (4*A+2*C*t)*t^2) := by
    induction t with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ T := by omega
      apply abel_step (hn k hk) (fun he => by simp [he,m,h₀]) (ih hk)
      have hn' (t : ℕ) : K*(J * (F t).card) = ∑ _ ∈ F t, K * J := by
        rw [sum_const,smul_eq_mul]; ring
      unfold m n
      rw [hn',hn',sum_mul,sum_mul]
      unfold F
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro b hb
      by_cases h : r b ≤ k
      · simp [h, Nat.le_succ_of_le h, add_comm]
      by_cases h' : r b ≤ k+1
      · have hh : r b = k+1 := by omega
        simpa [h,h',hh] using hf b hb
      · simp [h,h']
  have he : F T = S := filter_true_of_mem (fun b hb => (hr b hb).2)
  by_cases hT : T = 0
  · rw [←he,hT,h₀]
    simp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hT) 2)
  have hfinal := ht T le_rfl
  have hm : m T = ∑ b ∈ S, f b := by unfold m; rw [he]
  rw [hm] at hfinal
  have hlast : n T ≤ A*T+C*T^3 := hn T le_rfl
  linarith only [hfinal,Nat.mul_le_mul_left K hlast, Nat.zero_le (K*A*T)]

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.abel_count
