module

public import Mathlib
public import PrimeTwists.Theta

@[expose] public section

/-!
# The first separating level of a filtration

We use submodules of the coefficient space over the integer ring. Thus
the coefficient field can contain the denominators of the linear functional
at the fixed Fourier index. Taking the first level that fails detects a
minimum without having to normalize the ramification degree.
-/
namespace PrimeTwists

variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- The primary example is 2^k times the ring of integers inside its
fraction field, or the same submodules inside a common completion. -/
structure Filtration (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] where
  level : ℕ → Submodule R B
  anti : Antitone level
  twice : ∀ k x, x ∈ level k → (2 : ℕ) • x ∈ level (k + 1)

/-- All the inputs belong to level k, and at least one fails at the next
level. The original witness need not attain this first failure. -/
theorem Filtration.first_gap (J : Filtration R B) (S : ℕ → Prop) (F : ℕ → B)
    (t : ℕ) (hint : ∀ n, S n → F n ∈ J.level 0)
    (hw : ∃ n, S n ∧ F n ∉ J.level t) :
    ∃ k, k + 1 ≤ t ∧ (∀ n, S n → F n ∈ J.level k) ∧
      ∃ n, S n ∧ F n ∉ J.level (k+1) := by
  classical
  let P : ℕ → Prop := fun j => ∃ n, S n ∧ F n ∉ J.level j
  have h : ∃ j, P j := ⟨t, hw⟩
  have hgap := Nat.find_spec h
  have hbound := Nat.find_min' h (show P t from hw)
  cases eq : Nat.find h with
  | zero =>
    rw [eq] at hgap
    obtain ⟨n, hn, hnot⟩ := hgap
    exact (hnot (hint n hn)).elim
  | succ k =>
    rw [eq] at hgap hbound
    refine ⟨k, hbound, ?_, hgap⟩
    intro n hn
    by_contra hnot
    exact Nat.find_min h (show k < Nat.find h by rw [eq]; exact Nat.lt_succ_self k)
      ⟨n, hn, hnot⟩

/-- On a positive residue-class restriction, the nonzero pairs in the
unary theta series are all one level deeper. -/
theorem Filtration.theta_iff (J : Filtration R B) (S : ℕ → Prop) (F : ℕ → B)
    (M k : ℕ) (hM : 0 < M) (hpos : ∀ n, S n → 0 < n)
    (hres : ∀ n m, S n → 0 < m → m % M = n % M → S m)
    (hint : ∀ n, S n → F n ∈ J.level k)
    {n : ℕ} (hn : S n) :
    thetaMix M F n ∈ J.level (k + 1) ↔ F n ∈ J.level (k + 1) := by
  rw [thetaMix_eq M F n hM (hpos n hn)]
  have hsum : (∑ j ∈ (Finset.Icc 1 n).filter (fun j => M * j^2 < n),
      (2 : ℕ) • F (n - M * j^2)) ∈ J.level (k+1) := by
    apply Submodule.sum_mem
    intro j hj
    have lt := (Finset.mem_filter.mp hj).2
    exact J.twice _ _ (hint _ (hres n _ hn (Nat.sub_pos_of_lt lt) (theta_shift_mod lt.le)))
  constructor
  · intro ha
    simpa using (J.level (k+1)).sub_mem ha hsum
  · exact fun hf => (J.level (k+1)).add_mem hf hsum

/-- A concrete filtration measuring divisibility by powers of 2. -/
def powerFiltration (R : Type*) [CommRing R] : Filtration R R where
  level k := (Ideal.span {(2 : R) ^ k} : Ideal R)
  anti := by
    intro a b hab x hx
    rw [Ideal.mem_span_singleton] at hx ⊢
    exact dvd_trans (pow_dvd_pow (2 : R) hab) hx
  twice := by
    intro k x hx
    rw [Ideal.mem_span_singleton] at hx ⊢
    rw [pow_succ', two_nsmul, ← two_mul]
    exact mul_dvd_mul_left (2 : R) hx

#print axioms Filtration.first_gap
#print axioms Filtration.theta_iff
#print axioms powerFiltration
end PrimeTwists
