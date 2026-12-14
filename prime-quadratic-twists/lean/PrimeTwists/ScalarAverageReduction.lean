module

public import PrimeTwists.ScalarRoots

@[expose] public section

/-!
# Leading terms of products of integral matrices

Modulo 2^(2n), an element 1 + 2^n X is determined by X modulo 2^n.
Its leading term is additive under multiplication and equivariant under
conjugation. All reductions here are entrywise.
-/

namespace PrimeTwists.Kummer

open Matrix

theorem red_two_pow_zero_iff {n : ℕ} {a : ℤ_[2]} :
    PadicInt.toZModPow n a = 0 ↔ (2 : ℤ_[2]) ^ n ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]

theorem redMat_smul (n : ℕ) (a : ℤ_[2]) (X : Mat) :
    redMat n (a • X) = PadicInt.toZModPow n a • redMat n X := by
  exact Matrix.ext fun i j => map_mul (PadicInt.toZModPow n) a (X i j)

namespace ScalarAverage

variable {G : Type*} [Group G]

/-- The matrix X represents the leading term of ρ(g) − 1, up to precision 2n. -/
def Leading (ρ : G →* Mat) (n : ℕ) (g : G) (X : Mat) : Prop :=
  redMat (2 * n) (ρ g) = redMat (2 * n) (1 + (2 : ℤ_[2]) ^ n • X)

variable {ρ : G →* Mat} {n : ℕ} {g h : G} {X Y : Mat}

/-- The leading term at level n exists for every element congruent to one. -/
theorem leading_of_red_one (hg : redMat n (ρ g) = 1) : ∃ X, Leading ρ n g X := by
  obtain ⟨X, hX⟩ := (ScalarRoots.at_one n _).mp hg
  exact ⟨X, congrArg (redMat (2 * n)) hX⟩

theorem Leading.red_one (hg : Leading ρ n g X) : redMat n (ρ g) = 1 := by
  rw [ScalarRoots.lower (show n ≤ 2 * n by omega) hg, map_add, map_one,
    ScalarRoots.zero_smul, add_zero]

theorem Leading.mul (hg : Leading ρ n g X) (hh : Leading ρ n h Y) :
    Leading ρ n (g * h) (X + Y) := by
  unfold Leading at *
  rw [map_mul, map_mul, hg, hh, ← map_mul]
  refine (ScalarRoots.congr_iff _ _ _).mpr ⟨X * Y, ?_⟩
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_add, two_mul, smul_add]
  abel

theorem Leading.conj (hg : Leading ρ n g X) (t : G) :
    Leading ρ n (t * g * t⁻¹) (ρ t * X * ρ t⁻¹) := by
  unfold Leading at *
  rw [map_mul, map_mul, map_mul, map_mul, hg, ← map_mul, ← map_mul, mul_add, mul_one,
    add_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]

theorem Leading.pow (hg : Leading ρ n g X) (r : ℕ) :
    Leading ρ n (g ^ r) ((r : ℤ_[2]) • X) := by
  induction r with
  | zero => simp [Leading]
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact ih.mul hg

/-- A term whose nonscalar part is divisible by 2^n gives a genuine scalar
congruence at level 2n. -/
theorem Leading.scalar {a u : ℤ_[2]} {C : Mat}
    (hg : Leading ρ n g (a • (1 : Mat) + u • C))
    (hu : PadicInt.toZModPow n u = 0) :
    ∃ s : ℤ_[2], redMat (2 * n) (ρ g) = redMat (2 * n) (s • (1 : Mat)) := by
  obtain ⟨v, hv⟩ := red_two_pow_zero_iff.mp hu
  refine ⟨1 + (2 : ℤ_[2]) ^ n * a, hg.trans ?_⟩
  rw [hv, smul_add, smul_smul, smul_smul (2 ^ n : ℤ_[2]) _ C, ← mul_assoc, ← pow_add,
    ← two_mul, mul_smul _ v C, add_smul, one_smul, ← add_assoc, map_add, ScalarRoots.zero_smul,
    add_zero]

end ScalarAverage

#print axioms redMat_smul
#print axioms ScalarAverage.Leading.mul
#print axioms ScalarAverage.Leading.conj
#print axioms ScalarAverage.Leading.scalar

end PrimeTwists.Kummer
