import IncidenceHeight

/-!
# Repeated roots of small binary quadratics

A primitive vector cutting out the repeated-root line has squared
Euclidean length at most the sum of the absolute values of the two
diagonal coefficients. This uses integrality of the rank-one matrix,
including its off-diagonal coefficient.
-/
namespace TwoMarked.Incidence
open TwoMarked.Flags
open scoped Classical

theorem primitive_pair {a b : ℤ} (ha : a ≠ 0) :
    ∃ A B d : ℤ, d ≠ 0 ∧ a = d*A ∧ b = d*B ∧ IsCoprime A B := by
  let d : ℤ := Int.gcd a b
  have hd : d ≠ 0 := by unfold d; exact_mod_cast Int.gcd_ne_zero_left (b := b) ha
  obtain ⟨A,hA⟩ := Int.gcd_dvd_left a b
  obtain ⟨B,hB⟩ := Int.gcd_dvd_right a b
  obtain ⟨u,v,h⟩ := Int.gcd_dvd_iff.mp (dvd_refl (Int.gcd a b))
  change d = a*u+b*v at h
  change a = d*A at hA
  change b = d*B at hB
  refine ⟨A,B,d,hd,hA,hB,u,v,?_⟩
  apply mul_left_cancel₀ hd
  rw [hA,hB] at h
  linear_combination -h

theorem square_pair {a b c : ℤ} (ha : a ≠ 0) (h : a*c = b^2) :
    ∃ A B m : ℤ, A ≠ 0 ∧ m ≠ 0 ∧ IsCoprime A B ∧
      a = m*A^2 ∧ b = m*A*B ∧ c = m*B^2 := by
  obtain ⟨A,B,d,hd,hA,hB,hcop⟩ := primitive_pair (b:=b) ha
  have hA' : A ≠ 0 := by intro e; rw [e,mul_zero] at hA; contradiction
  rw [hA,hB] at h
  have h' : A*c = d*B^2 := by
    apply mul_left_cancel₀ hd
    linear_combination h
  obtain ⟨m,hm⟩ := hcop.pow_right.dvd_of_dvd_mul_right (show A ∣ d*B^2 from ⟨c,h'.symm⟩)
  have hm' : m ≠ 0 := by intro e; rw [e,mul_zero] at hm; contradiction
  refine ⟨A,B,m,hA',hm',hcop,?_,?_,?_⟩
  · rw [hA,hm]; ring
  · rw [hB,hm]; ring
  · apply mul_left_cancel₀ hA'
    rw [h',hm]; ring

theorem square_sum {a b c A B m : ℤ} (hm : m ≠ 0)
    (ha : a = m*A^2) (_hb : b = m*A*B) (hc : c = m*B^2) :
    (A:ℝ)^2 + (B:ℝ)^2 ≤ |(a:ℝ)| + |(c:ℝ)| := by
  have h : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by
    have := abs_pos.mpr hm; omega)
  rw [ha,hc,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_pow,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg (A:ℝ)),abs_of_nonneg (sq_nonneg (B:ℝ))]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) h)
    (le_mul_of_one_le_left (sq_nonneg _) h)

theorem exclude_root {p : ℕ} (hp : p.Prime) {x : Flag p} (hx : Balanced x)
    {a b c : ℤ} (i : Fin 4)
    (h₀ : (p:ℤ) ∣ lift x i 0 * a + lift x i 1 * b)
    (h₁ : (p:ℤ) ∣ lift x i 0 * b + lift x i 1 * c)
    (hs : |(a:ℝ)| + |(c:ℝ)| < ((p:ℝ)^((49:ℝ)/100))^2)
    (hne : ¬ (p:ℤ) ∣ a ∨ ¬ (p:ℤ) ∣ c) : a*c - b^2 ≠ 0 := by
  intro hd
  have h := sub_eq_zero.mp hd
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rcases hne with ha|hc
  · obtain ⟨A,B,m,hA,hm,_,h₁',h₂',h₃'⟩ := square_pair
      (show a ≠ 0 by intro e; rw [e] at ha; exact ha (dvd_zero _)) h
    have hnd : ¬ (p:ℤ) ∣ m*A := by
      intro hh
      apply ha
      rw [h₁',sq,← mul_assoc]
      exact dvd_mul_of_dvd_left hh _
    have hdiv : (p:ℤ) ∣ m*A*(lift x i 0 * A + lift x i 1 * B) := by
      convert h₀ using 1
      rw [h₁',h₂']; ring
    exact hA (no_dead_pair x hx i A B ((hp'.dvd_mul.mp hdiv).resolve_left hnd)
      (lt_of_le_of_lt (square_sum hm h₁' h₂' h₃') hs)).1
  · rw [mul_comm] at h
    obtain ⟨C,B,m,hC,hm,_,h₁',h₂',h₃'⟩ := square_pair
      (show c ≠ 0 by intro e; rw [e] at hc; exact hc (dvd_zero _)) h
    have hnd : ¬ (p:ℤ) ∣ m*C := by
      intro hh
      apply hc
      rw [h₁',sq,← mul_assoc]
      exact dvd_mul_of_dvd_left hh _
    have hdiv : (p:ℤ) ∣ m*C*(lift x i 0 * B + lift x i 1 * C) := by
      convert h₁ using 1
      rw [h₁',h₂']; ring
    exact hC (no_dead_pair x hx i B C ((hp'.dvd_mul.mp hdiv).resolve_left hnd)
      (by linarith [square_sum hm h₁' h₂' h₃'])).2

end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.exclude_root
