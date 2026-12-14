module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Signed theta coefficients in §6

The coefficient of the product allows the constant term of the input
series. At the odd indices under consideration the constant term never
occurs, so the strictly positive shifts suffice.
-/

namespace PrimeTwists

/-- A finite presentation of the signed integers satisfying the strict bound. -/
def thetaIndices (M n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun j => M * j.natAbs ^ 2 < n)

/-- For positive scale, the enclosing interval loses no integer. -/
theorem mem_thetaIndices {M n : ℕ} (hM : 0 < M) (j : ℤ) :
    j ∈ thetaIndices M n ↔ M * j.natAbs ^ 2 < n := by
  simp only [thetaIndices, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  have hb : j.natAbs < n := by
    rw [sq] at hj
    exact lt_of_le_of_lt ((Nat.le_mul_self _).trans (Nat.le_mul_of_pos_left _ hM)) hj
  omega

/-- Signed theta sum using precisely the strictly positive input indices. -/
def thetaMix {B : Type*} [AddCommGroup B] (M : ℕ) (F : ℕ → B) (n : ℕ) : B :=
  ∑ j ∈ thetaIndices M n, F (n - M * j.natAbs ^ 2)

/-- Split the signed indices into the singleton zero and two copies of the
positive indices. The explicit images retain the signs for reindexing. -/
private theorem thetaIndices_split (M n : ℕ) (hM : 0 < M) (hn : 0 < n) :
    let P := (Finset.Icc 1 n).filter (fun j => M * j ^ 2 < n)
    thetaIndices M n =
      insert 0 (P.image (fun j : ℕ => (j : ℤ)) ∪ P.image (fun j : ℕ => -(j : ℤ))) := by
  dsimp only
  ext j
  simp only [mem_thetaIndices hM, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hj
    by_cases hz : j = 0
    · exact Or.inl hz
    have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      ((mem_thetaIndices hM j).mpr hj)).1)
    have hp : 1 ≤ j.natAbs ∧ j.natAbs ≤ n := by omega
    by_cases hs : 0 < j
    · exact Or.inr (Or.inl ⟨j.natAbs, ⟨hp, hj⟩, by omega⟩)
    · exact Or.inr (Or.inr ⟨j.natAbs, ⟨hp, hj⟩, by omega⟩)
  · rintro (rfl | ⟨k, ⟨_, hk⟩, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩)
    · simp [hn]
    · simpa using hk
    · simpa using hk

/-- Pair the summands at opposite nonzero integers and keep the zero summand. -/
theorem thetaMix_eq {B : Type*} [AddCommGroup B] (M : ℕ) (F : ℕ → B) (n : ℕ)
    (hM : 0 < M) (hn : 0 < n) :
    thetaMix M F n = F n + ∑ j ∈ (Finset.Icc 1 n).filter (fun j => M * j ^ 2 < n),
      (2 : ℕ) • F (n - M * j ^ 2) := by
  let P := (Finset.Icc 1 n).filter (fun j => M * j ^ 2 < n)
  have hp (j : ℕ) (hj : j ∈ P) : 1 ≤ j :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hz : (0 : ℤ) ∉
      P.image (fun j : ℕ => (j : ℤ)) ∪ P.image (fun j : ℕ => -(j : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image]
    rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩) <;> have := hp j hj <;> omega
  have hd : Disjoint (P.image (fun j : ℕ => (j : ℤ)))
      (P.image (fun j : ℕ => -(j : ℤ))) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
    obtain ⟨k, _, hki⟩ := Finset.mem_image.mp hi'
    have := hp j hj
    omega
  have posInj : Function.Injective (fun j : ℕ => (j : ℤ)) := by
    intro a b h
    exact Int.ofNat_inj.mp h
  have negInj : Function.Injective (fun j : ℕ => -(j : ℤ)) := by
    intro a b h
    exact posInj (neg_injective h)
  rw [thetaMix, thetaIndices_split M n hM hn, Finset.sum_insert hz, Finset.sum_union hd,
    Finset.sum_image posInj.injOn, Finset.sum_image negInj.injOn]
  simp [P, two_nsmul, Finset.sum_add_distrib]

/-- Subtracting a multiple of the modulus preserves the residue whenever
the subtraction is exact in the natural numbers. -/
theorem theta_shift_mod {M n j : ℕ} (hj : M * j ^ 2 ≤ n) :
    (n - M * j ^ 2) % M = n % M := by
  calc
    _ = ((n - M * j ^ 2) + M * j ^ 2) % M := by rw [Nat.add_mul_mod_self_left]
    _ = _ := by rw [Nat.sub_add_cancel hj]

/-- Every positive shift remains in the same union of residue classes. -/
theorem theta_shift_mem {M n j : ℕ} (S : ℕ → Prop)
    (hS : ∀ a b, a % M = b % M → (S a ↔ S b))
    (hn : S n) (hj : M * j ^ 2 < n) : S (n - M * j ^ 2) :=
  (hS _ _ (theta_shift_mod hj.le)).mpr hn

/-- The coefficient at r in the product with the theta series of scale D.
The bound is inclusive, so a shift landing on input index zero is retained. -/
def thetaCoeff {B : Type*} [AddCommGroup B] (D : ℕ) (F : ℕ → B) (r : ℕ) : B :=
  ∑ j ∈ thetaIndices D (r + 1), F (r - D * j.natAbs ^ 2)

/-- At index A n the scale A M cancels. Parity rules out the endpoint. -/
theorem thetaCoeff_at_mul {B : Type*} [AddCommGroup B] {A M n : ℕ}
    (F : ℕ → B) (hA : 0 < A) (hM : 0 < M) (he : Even M) (ho : Odd n) :
    thetaCoeff (A * M) F (A * n) = thetaMix M (fun k => F (A * k)) n := by
  have hs : thetaIndices (A * M) (A * n + 1) = thetaIndices M n := by
    ext j
    rw [mem_thetaIndices (Nat.mul_pos hA hM), mem_thetaIndices hM,
      Nat.lt_succ_iff, Nat.mul_assoc, Nat.mul_le_mul_left_iff hA]
    have hne : M * j.natAbs ^ 2 ≠ n := by
      intro h
      exact Nat.not_even_iff_odd.mpr ho (h ▸ he.mul_right _)
    omega
  rw [thetaCoeff, thetaMix, hs]
  exact Finset.sum_congr rfl (fun j _ => by rw [Nat.mul_assoc, Nat.mul_sub])

/-- The paired coefficient difference in equation (6.1). -/
theorem thetaCoeff_sub_at_mul {B : Type*} [AddCommGroup B] {A M n : ℕ}
    (F : ℕ → B) (hA : 0 < A) (hM : 0 < M) (he : Even M) (ho : Odd n) :
    thetaCoeff (A * M) F (A * n) - F (A * n) =
      (2 : ℕ) • ∑ j ∈ (Finset.Icc 1 n).filter (fun j => M * j ^ 2 < n),
        F (A * (n - M * j ^ 2)) := by
  rw [thetaCoeff_at_mul F hA hM he ho, thetaMix_eq M _ n hM (by obtain ⟨k,hk⟩ := ho; omega),
    add_sub_cancel_left, Finset.smul_sum]

#print axioms mem_thetaIndices
#print axioms thetaMix_eq
#print axioms theta_shift_mod
#print axioms theta_shift_mem
#print axioms thetaCoeff_at_mul
#print axioms thetaCoeff_sub_at_mul

end PrimeTwists
