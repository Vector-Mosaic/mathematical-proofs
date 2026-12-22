import TransferenceSum

/-!
# Incidences of singular flags

The coefficient space here is the actual integer box of the transference
lemma. The three exceptional supports separate a fixed integral set E
from a varying set F p of accidental reductions. Nothing in the count
assumes smoothness, multiplicity one, or primality of a member of P.
-/

namespace TwoMarked.Incidence

open Finset TwoMarked.Transference TwoMarked.Flags
open scoped Classical

noncomputable section

abbrev Tensor := Vec 16

/-- Number of selected singular flags of an individual integral tensor. -/
def count {p : ℕ} (X : Finset (Flag p)) (B : Tensor) : ℕ :=
  (X.filter fun x => B ∈ A x).card

theorem reverse {p : ℕ} (X : Finset (Flag p)) (r : ℝ) :
    (∑ x ∈ X, (N (A x) r : ℝ)) =
      ∑ B ∈ cube 16 ⌊r⌋₊, (count X B : ℝ) := by
  simp only [N, points, count, ← sum_boole]
  rw [sum_comm]

def hit (E : Finset Tensor) (B : Tensor) : ℝ := if B ∈ E then 1 else 0

theorem sum_hit (S E : Finset Tensor) : ∑ B ∈ S, hit E B ≤ (E.card : ℝ) := by
  simp only [hit, sum_boole]
  exact_mod_cast card_le_card (show S.filter (· ∈ E) ⊆ E from fun _ h => (mem_filter.mp h).2)

theorem contribution (P : Finset ℕ) (S E : Finset Tensor) (F : ℕ → Finset Tensor)
    {T r σ K : ℝ} {d j : ℕ} (hd : d + 3 + 3*j = 16)
    (hP : (P.card : ℝ) ≤ 2*T) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (hσ : 0 ≤ σ) (hg : T * r^σ ≤ r^3)
    (hK : 0 ≤ K) (he : (E.card : ℝ) ≤ K * r^d * r^σ)
    (hf : (∑ p ∈ P, ((F p).card : ℝ)) ≤ K * r^(d+3)) :
    ∑ p ∈ P, ∑ B ∈ S, T^j * (hit E B + hit (F p) B) ≤ 3*K*r^16 := by
  have ht : 0 < T := by linarith
  have hr' : 0 < r := by linarith
  have htr : T ≤ r^3 :=
    (le_mul_of_one_le_right ht.le (Real.one_le_rpow hr hσ)).trans hg
  have h1 : (P.card : ℝ) * E.card ≤ 2*K*r^(d+3) := by
    calc
      _ ≤ (2*T) * (K * r^d * r^σ) := mul_le_mul hP he (by positivity) (by positivity)
      _ = 2*K*r^d*(T*r^σ) := by ring
      _ ≤ 2*K*r^d*(r^3) := by gcongr
      _ = _ := by rw [pow_add]; ring
  calc
    _ = T^j * (∑ p ∈ P, ∑ B ∈ S, (hit E B + hit (F p) B)) := by
      simp only [Finset.mul_sum]
    _ ≤ T^j * (∑ p ∈ P, ((E.card : ℝ) + (F p).card)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro p _
      rw [sum_add_distrib]
      exact add_le_add (sum_hit S E) (sum_hit S (F p))
    _ = T^j * ((P.card : ℝ) * E.card + ∑ p ∈ P, ((F p).card : ℝ)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (r^3)^j * (2*K*r^(d+3) + K*r^(d+3)) := by
      apply mul_le_mul (pow_le_pow_left₀ ht.le htr j) (add_le_add h1 hf)
        (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← hd, pow_add r (d+3)]; ring

/-- A cover by exact tensors and accidental reductions at a prime.
The ordinary, one-parameter and two-parameter strata use dimensions
13, 10 and 7 for counts of integer points. -/
structure Cover (P : Finset ℕ) (r σ K : ℝ) (d : ℕ) where
  E : Finset Tensor
  F : ℕ → Finset Tensor
  exact_bound : (E.card : ℝ) ≤ K * r^d * r^σ
  mod_bound : (∑ p ∈ P, ((F p).card : ℝ)) ≤ K * r^(d+3)

def Cover.wt {P : Finset ℕ} {r σ K : ℝ} {d : ℕ}
    (C : Cover P r σ K d) (p : ℕ) (B : Tensor) : ℝ :=
  hit C.E B + hit (C.F p) B

/-- Local bounds, prior to taking any average. These require no relation
between the different choices of the three covers. -/
structure Strata (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)) (T r σ K : ℝ) where
  isolated : Cover P r σ K 13
  curve : Cover P r σ K 10
  surface : Cover P r σ K 7
  local_bound : ∀ p ∈ P, ∀ B ∈ cube 16 ⌊r⌋₊, (count (X p) B : ℝ) ≤
    K * (isolated.wt p B + T * curve.wt p B + T^2 * surface.wt p B +
      T^4 * hit {0} B)

/-- Sum of the pointwise bounds. Including the zero tensor costs O(T^5). -/
theorem sum_strata (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)) {T r σ K : ℝ}
    (hP : ∀ p ∈ P, T ≤ p ∧ (p : ℝ) < 2*T)
    (hT : 1 ≤ T) (hr : 1 ≤ r) (hσ : 0 ≤ σ)
    (hg : T*r^σ ≤ r^3) (hK : 0 ≤ K) (c : Strata P X T r σ K) :
    (∑ p ∈ P, ∑ x ∈ X p, (N (A x) r : ℝ)) ≤ (K * (9*K+2)) * r^16 := by
  have ht : 0 < T := by linarith
  have hc : (P.card : ℝ) ≤ 2*T := by
    have hsub : P ⊆ Icc 1 ⌊2 * T⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨by exact_mod_cast hT.trans (hP p hp).1, Nat.le_floor (hP p hp).2.le⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * T)).mp h
  let S := cube 16 ⌊r⌋₊
  have hi := contribution P S _ _ (show 13 + 3 + 3*0 = 16 by decide) hc hT hr hσ hg hK
    c.isolated.exact_bound c.isolated.mod_bound
  have hcur := contribution P S _ _ (show 10 + 3 + 3*1 = 16 by decide) hc hT hr hσ hg hK
    c.curve.exact_bound c.curve.mod_bound
  have hsur := contribution P S _ _ (show 7 + 3 + 3*2 = 16 by decide) hc hT hr hσ hg hK
    c.surface.exact_bound c.surface.mod_bound
  simp only [pow_zero, one_mul] at hi
  simp only [pow_one] at hcur
  have hz : ∑ _ ∈ P, ∑ B ∈ S, T^4 * hit {0} B ≤ 2*r^16 := by
    have hsing := sum_hit S {0}
    rw [card_singleton, Nat.cast_one] at hsing
    have htr : T ≤ r^3 :=
      (le_mul_of_one_le_right ht.le (Real.one_le_rpow hr hσ)).trans hg
    rw [sum_const,nsmul_eq_mul,← mul_sum]
    calc
      _ ≤ 2*T * (T^4 * 1) := by
        apply mul_le_mul hc (mul_le_mul_of_nonneg_left hsing (by positivity))
        · unfold hit; positivity
        · positivity
      _ = 2*T^5 := by ring
      _ ≤ 2*(r^3)^5 := by gcongr
      _ ≤ _ := by rw [← pow_mul]; gcongr; decide
  simp only [reverse]
  calc
    _ ≤ ∑ p ∈ P, ∑ B ∈ S, K * (c.isolated.wt p B + T * c.curve.wt p B +
        T^2 * c.surface.wt p B + T^4 * hit {0} B) :=
      sum_le_sum (fun p hp => sum_le_sum (c.local_bound p hp))
    _ ≤ _ := by
      simp only [← Finset.mul_sum, sum_add_distrib, Cover.wt]
      simp only [← Finset.mul_sum, sum_add_distrib] at hi hcur hsur hz
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      linarith only [hi, hcur, hsur, hz]

theorem incidence1499 (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p)) {H β K : ℝ}
    (hH : 1 ≤ H) (hβ : 0 < β) (hK : 0 ≤ K)
    (stratify : ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
      ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
      Nonempty (Strata Q X T (T^((1 : ℝ)/3+1/35976)) (1/35976) K)) :
    Incidence1499 P X H β (K*(9*K+2)) := by
  intro T h₁ h₂ Q hQ hp
  have ht := (Real.one_le_rpow hH hβ.le).trans h₁
  obtain ⟨s⟩ := stratify T h₁ h₂ Q hQ hp
  obtain ⟨_,_,hr,hg,_⟩ := scale_bounds ht (by norm_num : 0 < (1 : ℝ) / 4497)
    (by norm_num) (σ := (1 : ℝ)/35976) (η := (1 : ℝ)/17988) (by norm_num) (by norm_num) rfl
  exact sum_strata Q X hp ht hr (by norm_num) hg hK s

end
end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.incidence1499

