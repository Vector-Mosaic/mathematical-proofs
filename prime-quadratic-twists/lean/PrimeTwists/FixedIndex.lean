module

public import Mathlib

@[expose] public section

/-!
# A fixed coefficient and descent of the Hecke expansion

The selected Fourier coefficients belong to a field K. The eigenbasis expansion
may initially be given over a larger field L. One K-linear projection works for
all the equations at once. The resulting linear functional on eigenvalue tuples
is linear over the coefficient ring R, though its values and weights lie in K.
-/

namespace PrimeTwists

/-- Any system with finitely many unknowns over K that has a solution over L
has one over K. The set of equations, indexed by J, can be infinite. -/
theorem descend_linear_system {K L ι J : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] (t : J → ι → K) (y : J → K) (c : ι → L)
    (h : ∀ j, algebraMap K L (y j) = ∑ i, c i * algebraMap K L (t j i)) :
    ∃ b : ι → K, ∀ j, y j = ∑ i, b i * t j i := by
  -- Split the inclusion of K as a map of vector spaces.
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  refine ⟨fun i => π (c i), ?_⟩
  intro j
  calc
    y j = π (algebraMap K L (y j)) := (DFunLike.congr_fun hπ (y j)).symm
    _ = ∑ i, π (c i * algebraMap K L (t j i)) := by rw [h j, map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [mul_comm (c i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Evaluation against the descended weights, with scalars restricted to R.
In the valuation argument R is the valuation ring and K its field of fractions. -/
def fixedIndexLinear (R : Type*) {K ι : Type*} [CommRing R] [Field K]
    [Algebra R K] [Fintype ι] (b : ι → K) : (ι → R) →ₗ[R] K where
  toFun x := ∑ i, b i * algebraMap R K (x i)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    change ∑ i, b i * algebraMap R K ((r • x) i) = r • ∑ i, b i * algebraMap R K (x i)
    rw [Algebra.smul_def r (∑ i, b i * algebraMap R K (x i)), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]

theorem fixedIndexLinear_apply {R K ι : Type*} [CommRing R] [Field K]
    [Algebra R K] [Fintype ι] (b : ι → K) (x : ι → R) :
    fixedIndexLinear R b x = ∑ i, b i * algebraMap R K (x i) := rfl

/-- Coefficient at A in the ordinary weight-two Hecke formula away from the level. -/
def heckeCoeff₂ {L : Type*} [Field L] (ξ : ℕ → L) (n : ℕ) (w : ℕ → L) (A : ℕ) : L :=
  ∑ d ∈ (Nat.gcd A n).divisors, (d : L) * ξ d * w (A * n / d ^ 2)

/-- Only coprimality of A and n is needed. A may have prime divisors in common
with the level of the forms. -/
theorem heckeCoeff₂_of_coprime {L : Type*} [Field L] (ξ : ℕ → L) (hξ : ξ 1 = 1)
    (w : ℕ → L) {A n : ℕ} (hcop : Nat.Coprime A n) :
    heckeCoeff₂ ξ n w A = w (A * n) := by
  simp [heckeCoeff₂, hcop.gcd_eq_one, hξ]

/-- The eigenrelation at the one fixed index A gives a common linear
functional on the tuples a(n) for every selected n. Algebraicity over K
is required only for the selected coefficients of W and the eigenvalues. -/
theorem fixed_index_descent {R K L ι : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Fintype ι] {A : ℕ}
    (selected : ℕ → Prop) (hcop : ∀ n, selected n → Nat.Coprime A n)
    (a : ℕ → ι → R) (W : ℕ → K) (Wᵢ : ι → ℕ → L) (c : ι → L)
    (ξ : ℕ → L) (hξ : ξ 1 = 1)
    (hdecomp : ∀ n, selected n → algebraMap K L (W (A * n)) = ∑ i, c i * Wᵢ i (A * n))
    (heigen : ∀ i n, selected n →
      heckeCoeff₂ ξ n (Wᵢ i) A = algebraMap K L (algebraMap R K (a n i)) * Wᵢ i A) :
    ∃ b : ι → K, ∀ n, selected n → W (A * n) = fixedIndexLinear R b (a n) := by
  let J := {n : ℕ // selected n}
  let t : J → ι → K := fun n i => algebraMap R K (a n.val i)
  let y : J → K := fun n => W (A * n.val)
  -- The coefficients at A can carry arbitrary factors from the level.
  let z : ι → L := fun i => c i * Wᵢ i A
  have hsys : ∀ n : J, algebraMap K L (y n) = ∑ i, z i * algebraMap K L (t n i) := by
    intro n
    dsimp [y, z, t]
    rw [hdecomp _ n.property]
    refine Finset.sum_congr rfl ?_
    intro i _
    have h := heigen i n.val n.property
    rw [heckeCoeff₂_of_coprime ξ hξ _ (hcop _ n.property)] at h
    rw [h, mul_assoc, mul_comm (Wᵢ i A)]
  obtain ⟨b, hb⟩ := descend_linear_system t y z hsys
  exact ⟨b, fun n hn => hb ⟨n, hn⟩⟩

/-- Derive the recurrence at arbitrary multiples of p from the prime-power
relations and coprime multiplicativity. The second term occurs exactly when
there are at least two copies of p in the new index. -/
theorem hecke_recurrence_of_prime_powers {R ι : Type*} [CommRing R]
    (ok : ℕ → Prop) (divclosed : ∀ n m, ok n → m ∣ n → ok m) (hzero : ¬ok 0)
    (a u : ℕ → ι → R) (d : ℕ → R)
    (hmul : ∀ m n, Nat.Coprime m n → ok (m * n) → a (m * n) = a m * a n)
    (hprime : ∀ p, Nat.Prime p → ok p → a p = u p)
    (hpow : ∀ p e, Nat.Prime p → ok (p ^ (e + 2)) →
      a (p ^ (e + 2)) = u p * a (p ^ (e + 1)) - d p • a (p ^ e)) :
    ∀ p n, Nat.Prime p → ok (p * n) →
      a (p * n) = u p * a n - (if p ∣ n then d p • a (n / p) else 0) := by
  intro p n hp hok
  by_cases hpn : p ∣ n
  · rw [ite_eq_left hpn]
    obtain ⟨m, rfl⟩ := hpn
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have hpm := divclosed _ _ hok (dvd_mul_left (p * m) p)
    have hm := divclosed _ _ hpm (dvd_mul_left m p)
    have hm0 : m ≠ 0 := fun h => hzero (h ▸ hm)
    -- Write m as a power of p times a coprime remainder.
    obtain ⟨k, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
    have hcop := hp.coprime_iff_not_dvd.mpr hr
    have step (e : ℕ) : p * (p ^ e * r) = p ^ (e + 1) * r := by
      rw [pow_succ', mul_assoc]
    rw [step, step] at hok
    rw [step] at hpm
    rw [step, step, hmul _ _ (hcop.pow_left _) hok, hmul _ _ (hcop.pow_left _) hpm,
      hmul _ _ (hcop.pow_left _) hm, hpow p k hp (divclosed _ _ hok (dvd_mul_right _ _)),
      sub_mul, mul_assoc, smul_mul_assoc]
  · rw [ite_eq_right hpn, sub_zero, hmul _ _ (hp.coprime_iff_not_dvd.mpr hpn) hok,
      hprime p hp (divclosed _ _ hok (dvd_mul_right _ _))]

#print axioms descend_linear_system
#print axioms fixed_index_descent
#print axioms hecke_recurrence_of_prime_powers

end PrimeTwists
