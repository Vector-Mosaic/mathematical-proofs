module

public import PrimeTwists.Kummer

@[expose] public section

/-!
# Eventual divisibility by squares in a compact two-adic matrix image

The leading matrices of elements congruent to 1 modulo `2 ^ n` form an
increasing family from level two onward. Finiteness modulo two forces its
stabilization. We correct a square root one digit at a time in the original
image. Compactness then supplies an element of the original group whose
image is an exact square root. The argument requires neither an open image
nor a choice of a one-parameter subgroup.
-/

noncomputable section
namespace PrimeTwists.Kummer

open Matrix

namespace ScalarRoots

/-- Equality after reduction means entrywise divisibility, bundled as
one integral error matrix. -/
theorem congr_iff (n : ℕ) (A B : Mat) :
    redMat n A = redMat n B ↔ ∃ X : Mat, A - B = (2 : ℤ_[2]) ^ n • X := by
  rw [← sub_eq_zero, ← map_sub]
  have hentry (C : Mat) (i j : Fin 2) :
      redMat n C i j = 0 ↔ (2 : ℤ_[2]) ^ n ∣ C i j := by
    change PadicInt.toZModPow n (C i j) = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]
  constructor
  · intro h
    have hd (i j : Fin 2) : (2 : ℤ_[2]) ^ n ∣ (A - B) i j :=
      (hentry _ _ _).mp (by rw [h]; rfl)
    choose f hf using hd
    exact ⟨Matrix.of f, Matrix.ext fun i j => hf i j⟩
  · rintro ⟨X, hX⟩
    exact Matrix.ext fun i j => (hentry _ _ _).mpr ⟨X i j, by rw [hX]; rfl⟩

theorem at_one (n : ℕ) (A : Mat) :
    redMat n A = 1 ↔ ∃ X : Mat, A = 1 + (2 : ℤ_[2]) ^ n • X := by
  rw [← map_one (redMat n), congr_iff]
  exact exists_congr fun _ => sub_eq_iff_eq_add'

theorem lower {m n : ℕ} (hmn : m ≤ n) {A B : Mat} (h : redMat n A = redMat n B) :
    redMat m A = redMat m B := by
  obtain ⟨X, hX⟩ := (congr_iff _ _ _).mp h
  refine (congr_iff _ _ _).mpr ⟨(2 : ℤ_[2]) ^ (n - m) • X, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hmn, hX]

theorem lower_one {m n : ℕ} (hmn : m ≤ n) {A : Mat} (h : redMat n A = 1) :
    redMat m A = 1 := by
  rw [← map_one (redMat n)] at h
  rw [← map_one (redMat m)]
  exact lower hmn h

theorem zero_smul (n : ℕ) (X : Mat) : redMat n ((2 : ℤ_[2]) ^ n • X) = 0 := by
  rw [← map_zero (redMat n), congr_iff]
  exact ⟨X, sub_zero _⟩

/-- Equal leading digits give equal matrices modulo the next power. -/
theorem same_digit (n : ℕ) {X Y : Mat} (h : redMat 1 X = redMat 1 Y) :
    redMat (n + 1) (1 + (2 : ℤ_[2]) ^ n • X) =
      redMat (n + 1) (1 + (2 : ℤ_[2]) ^ n • Y) := by
  obtain ⟨Z, hZ⟩ := (congr_iff _ _ _).mp h
  refine (congr_iff _ _ _).mpr ⟨Z, ?_⟩
  rw [add_sub_add_left_eq_sub, ← smul_sub, hZ, smul_smul, ← pow_add]

/-- The quadratic term in a square vanishes in the next leading digit
in the range used here, starting at level two. -/
theorem square_digit {n : ℕ} (hn : 2 ≤ n) (X : Mat) :
    ∃ Y : Mat, (1 + (2 : ℤ_[2]) ^ n • X) ^ 2 = 1 + (2 : ℤ_[2]) ^ (n + 1) • Y ∧
      redMat 1 Y = redMat 1 X := by
  refine ⟨X + (2 : ℤ_[2]) ^ (n - 1) • (X * X), ?_, ?_⟩
  · rw [sq, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_add, smul_add, smul_smul, ← pow_add,
      show n + 1 + (n - 1) = n + n by omega, pow_succ' _ n, mul_smul, two_smul]
    abel
  · have h := zero_smul (n - 1) (X * X)
    rw [← map_zero (redMat (n - 1))] at h
    rw [map_add, lower (show 1 ≤ n - 1 by omega) h, map_zero, add_zero]

variable {G : Type*} [Group G] (ρ : G →* Mat)

/-- Leading matrices of image elements in the nth congruence subgroup. -/
def leading (n : ℕ) : Set (MatMod 1) :=
  {D | ∃ (g : G) (X : Mat), ρ g = 1 + (2 : ℤ_[2]) ^ n • X ∧ redMat 1 X = D}

theorem leading_step {n : ℕ} (hn : 2 ≤ n) : leading ρ n ⊆ leading ρ (n + 1) := by
  rintro _ ⟨g, X, hg, rfl⟩
  obtain ⟨Y, hY, hred⟩ := square_digit hn X
  exact ⟨g ^ 2, Y, by rw [map_pow, hg, hY], hred⟩

theorem stabilizes :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ n ≥ b, leading ρ (n + 1) ⊆ leading ρ n := by
  let f (j : ℕ) := leading ρ (j + 2)
  have hm : Monotone f := monotone_nat_of_le_succ fun j =>
    leading_step ρ (show 2 ≤ j + 2 by omega)
  obtain ⟨_, ⟨b, rfl⟩, hmax⟩ := (Set.toFinite (Set.range f)).exists_maximal (Set.range_nonempty f)
  refine ⟨b + 2, by omega, fun n hn => ?_⟩
  have h : f (n - 2 + 1) ≤ f (n - 2) :=
    (hmax (Set.mem_range_self (n - 2 + 1)) (hm (by omega))).trans (hm (by omega))
  simpa only [f, show n - 2 + 1 + 2 = n + 1 by omega, Nat.sub_add_cancel (show 2 ≤ n by omega)]
    using h

/-- An element at level k commutes modulo `2 ^ (k+2)` with any element
congruent to the identity modulo four. -/
theorem commute_deep {k : ℕ} {A B : Mat} (ha : redMat k A = 1) (hb : redMat 2 B = 1) :
    Commute (redMat (k + 2) A) (redMat (k + 2) B) := by
  obtain ⟨X, rfl⟩ := (at_one _ _).mp ha
  obtain ⟨Y, rfl⟩ := (at_one _ _).mp hb
  rw [map_add, map_add, map_one]
  refine (Commute.one_left _).add_left ((Commute.one_right _).add_right ?_)
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, Nat.add_comm 2 k,
    zero_smul, zero_smul]

/-- An element at level `k + 1` has a square root modulo the next level
once the leading matrices have stabilized. -/
theorem digit_root {k : ℕ} (hk : 2 ≤ k)
    (he : leading ρ (k + 1) ⊆ leading ρ k) {d : G} (hd : redMat (k + 1) (ρ d) = 1) :
    ∃ v : G, redMat k (ρ v) = 1 ∧ redMat (k + 2) (ρ v ^ 2) = redMat (k + 2) (ρ d) := by
  obtain ⟨Y, hY⟩ := (at_one _ _).mp hd
  obtain ⟨v, X, hX, hXY⟩ := he (show redMat 1 Y ∈ leading ρ (k + 1) from ⟨d, Y, hY, rfl⟩)
  obtain ⟨Z, hZ, hZX⟩ := square_digit hk X
  refine ⟨v, (at_one _ _).mpr ⟨X, hX⟩, ?_⟩
  rw [hX, hZ, hY]
  exact same_digit _ (hZX.trans hXY)

/-- Correct the residual error inside the group. The original root and
the correction need only commute after reduction. -/
theorem lift_step {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (he : leading ρ (k + 1) ⊆ leading ρ k) {g h : G}
    (hh : redMat n (ρ h) = 1)
    (hs : redMat (k + 1) (ρ h ^ 2) = redMat (k + 1) (ρ g)) :
    ∃ u : G, redMat n (ρ u) = 1 ∧ redMat (k + 2) (ρ u ^ 2) = redMat (k + 2) (ρ g) := by
  have hd : redMat (k + 1) (ρ (g * (h ^ 2)⁻¹)) = 1 := by
    rw [map_mul, map_mul, ← hs, ← map_pow ρ h, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one]
  obtain ⟨v, hv, hs'⟩ := digit_root ρ (hn.trans hk) he hd
  have hcomm := commute_deep hv (lower_one hn hh)
  refine ⟨v * h, by rw [map_mul, map_mul, lower_one hk hv, hh, one_mul], ?_⟩
  rw [map_mul ρ, map_pow, map_mul, hcomm.mul_pow,
    ← map_pow (redMat (k + 2)) (ρ v), ← map_pow (redMat (k + 2)) (ρ h), hs',
    ← map_pow ρ h, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- The approximate square roots all lie in the prescribed first
congruence subgroup, independent of the requested precision. -/
theorem approximate {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ k ≥ n, leading ρ (k + 1) ⊆ leading ρ k)
    {g : G} (hg : redMat (n + 1) (ρ g) = 1) (j : ℕ) :
    ∃ h : G, redMat n (ρ h) = 1 ∧ redMat j (ρ h ^ 2) = redMat j (ρ g) := by
  have aux (k : ℕ) (hk : n ≤ k) :
      ∃ h : G, redMat n (ρ h) = 1 ∧ redMat (k + 1) (ρ h ^ 2) = redMat (k + 1) (ρ g) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨1, by rw [map_one, map_one], by rw [map_one, one_pow, map_one, hg]⟩
    | succ k hk ih =>
      obtain ⟨h, hh, hs⟩ := ih
      exact lift_step ρ hn hk (he k hk) hh hs
  obtain ⟨h, hh, hs⟩ := aux (j + n) (by omega)
  exact ⟨h, hh, lower (by omega) hs⟩

open Filter Topology

theorem continuous_redMat (n : ℕ) : Continuous (redMat n) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  exact (locally_constant n x (continuous_id.matrix_elem i j)).mono fun _ h => h.symm

end ScalarRoots

open ScalarRoots in
/-- In every continuous compact image in the integral two-adic matrix
monoid, squaring eventually hits every element one level deeper.
The square root is asserted in the image, with a lift in the given group. -/
theorem eventual_square_roots {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* Mat) (hc : Continuous ρ) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → ∀ g : G, redMat (n + 1) (ρ g) = 1 →
      ∃ h : G, redMat n (ρ h) = 1 ∧ ρ h ^ 2 = ρ g := by
  obtain ⟨b, hb, he⟩ := stabilizes ρ
  refine ⟨b, fun n hn g hg => ?_⟩
  let s (j : ℕ) : Set G :=
    {h | redMat n (ρ h) = 1 ∧ redMat j (ρ h ^ 2) = redMat j (ρ g)}
  have hne (j : ℕ) : (s j).Nonempty :=
    approximate ρ (hb.trans hn) (fun k hk => he k (hn.trans hk)) hg j
  have hclosed (j : ℕ) : IsClosed (s j) :=
    (isClosed_eq ((continuous_redMat n).comp hc) continuous_const).inter
      (isClosed_eq ((continuous_redMat j).comp (hc.pow 2)) continuous_const)
  have hnest (j : ℕ) : s (j + 1) ⊆ s j :=
    fun _ h => ⟨h.1, lower (Nat.le_succ j) h.2⟩
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hnest hne (hclosed 0).isCompact hclosed
  have hs := Set.mem_iInter.mp hh
  refine ⟨h, (hs 0).1, Matrix.ext fun i j => ?_⟩
  exact PadicInt.ext_of_toZModPow.mp fun k => Matrix.ext_iff.mpr (hs k).2 i j

#print axioms ScalarRoots.stabilizes
#print axioms ScalarRoots.digit_root
#print axioms ScalarRoots.lift_step
#print axioms ScalarRoots.approximate
#print axioms eventual_square_roots

end PrimeTwists.Kummer
end
