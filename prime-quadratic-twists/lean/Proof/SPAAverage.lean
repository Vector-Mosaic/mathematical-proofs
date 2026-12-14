import SPACong
noncomputable section
namespace PrimeTwists.ShaProof.Scalar
open Matrix
open scoped Topology
variable {p : ℕ} [Fact p.Prime]

open PrimeTwists.Kummer.ScalarAverage (twice_averaged)

theorem red_pow_zero_iff {n : ℕ} {a : ℤ_[p]} :
    PadicInt.toZModPow n a = 0 ↔ (p : ℤ_[p]) ^ n ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem redMat_smul (n : ℕ) (a : ℤ_[p]) (X : Mat p) :
    redMat p n (a • X) = PadicInt.toZModPow n a • redMat p n X := by
  exact Matrix.ext fun i j => map_mul (PadicInt.toZModPow n) a (X i j)

variable {G : Type*} [Group G]

/-- The matrix X represents the leading term of ρ(g) − 1, up to precision 2n. -/
def Leading (ρ : G →* Mat p) (n : ℕ) (g : G) (X : Mat p) : Prop :=
  redMat p (2 * n) (ρ g) = redMat p (2 * n) (1 + (p : ℤ_[p]) ^ n • X)

variable {ρ : G →* Mat p} {n : ℕ} {g h : G} {X Y : Mat p}

/-- The leading term at level n exists for every element congruent to one. -/
theorem leading_of_red_one (hg : redMat p n (ρ g) = 1) : ∃ X, Leading ρ n g X := by
  obtain ⟨X, hX⟩ := (at_one n _).mp hg
  exact ⟨X, congrArg (redMat p (2 * n)) hX⟩

theorem Leading.red_one (hg : Leading ρ n g X) : redMat p n (ρ g) = 1 := by
  rw [lower (show n ≤ 2 * n by omega) hg, map_add, map_one,
    zero_smul, add_zero]

theorem Leading.mul (hg : Leading ρ n g X) (hh : Leading ρ n h Y) :
    Leading ρ n (g * h) (X + Y) := by
  unfold Leading at *
  rw [map_mul, map_mul, hg, hh, ← map_mul]
  refine (congr_iff _ _ _).mpr ⟨X * Y, ?_⟩
  rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_add, two_mul, smul_add]
  abel

theorem Leading.conj (hg : Leading ρ n g X) (t : G) :
    Leading ρ n (t * g * t⁻¹) (ρ t * X * ρ t⁻¹) := by
  unfold Leading at *
  rw [map_mul, map_mul, map_mul, map_mul, hg, ← map_mul, ← map_mul, mul_add, mul_one,
    add_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]

theorem Leading.pow (hg : Leading ρ n g X) (r : ℕ) :
    Leading ρ n (g ^ r) ((r : ℤ_[p]) • X) := by
  induction r with
  | zero => simp [Leading]
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact ih.mul hg

/-- A term whose nonscalar part is divisible by p^n gives a genuine scalar
congruence at level 2n. -/
theorem Leading.scalar {a u : ℤ_[p]} {C : Mat p}
    (hg : Leading ρ n g (a • (1 : Mat p) + u • C))
    (hu : PadicInt.toZModPow n u = 0) :
    ∃ s : ℤ_[p], redMat p (2 * n) (ρ g) = redMat p (2 * n) (s • (1 : Mat p)) := by
  obtain ⟨v, hv⟩ := red_pow_zero_iff.mp hu
  refine ⟨1 + (p : ℤ_[p]) ^ n * a, hg.trans ?_⟩
  rw [hv, smul_add, smul_smul, smul_smul ((p : ℤ_[p]) ^ n) _ C, ← mul_assoc, ← pow_add,
    ← two_mul, mul_smul _ v C, add_smul, one_smul, ← add_assoc, map_add, zero_smul,
    add_zero]

/-- The word whose leading term is X + C X C when c is an involution. -/
def pair (c g : G) := g * (c * g * c)

theorem Leading.pairing {n : ℕ} {g c : G} {X : Mat p}
    (hg : Leading ρ n g X) (hc : c * c = 1) :
    Leading ρ n (pair c g) (X + ρ c * X * ρ c) := by
  have h := hg.mul (hg.conj c)
  rwa [inv_eq_of_mul_eq_one_right hc] at h

theorem det_pair (ρ : G →* Mat p) (c g : G) (hd : (ρ c).det = -1) :
    (ρ (pair c g)).det = (ρ g).det ^ 2 := by
  simp only [pair, map_mul, det_mul, hd]
  ring

theorem det_conj (ρ : G →* Mat p) (h g : G) :
    (ρ (h * g * h⁻¹)).det = (ρ g).det := by
  rw [map_mul, map_mul, det_mul, det_mul, mul_comm (ρ h).det, mul_assoc, ← det_mul,
    ← map_mul, mul_inv_cancel, map_one, det_one, mul_one]

/-- An element scalar to precision 2n, with determinant an explicit power
of the starting determinant. The input g need only be trivial to precision n. -/
theorem scalar_average {G : Type*} [Group G] (ρ : G →* Mat p) (c h g : G)
    (hc : c * c = 1) (hd : (ρ c).det = -1) (n r : ℕ)
    (hg : redMat p n (ρ g) = 1)
    (hr : PadicInt.toZModPow n ((ρ c * ρ h * ρ c * ρ h⁻¹).trace + (r : ℤ_[p])) = 0) :
    ∃ y : G, redMat p n (ρ y) = 1 ∧ (ρ y).det = (ρ g).det ^ (4 + 2 * r) ∧
      ∃ s : ℤ_[p], redMat p (2 * n) (ρ y) = redMat p (2 * n) (s • (1 : Mat p)) := by
  obtain ⟨X, hX⟩ := leading_of_red_one hg
  have hU := hX.pairing hc
  have hY := ((hU.conj h).pairing hc).mul (hU.pow r)
  refine ⟨pair c (h * pair c g * h⁻¹) * (pair c g) ^ r, hY.red_one, ?_, ?_⟩
  · rw [map_mul, det_mul, det_pair ρ _ _ hd, det_conj, det_pair ρ _ _ hd,
      map_pow, det_pow, det_pair ρ _ _ hd, ← pow_mul, ← pow_mul, ← pow_add]
  · have hC : ρ c * ρ c = 1 := by rw [← map_mul, hc, map_one]
    have hk : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have kh : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [twice_averaged hC hd hk kh X (r : ℤ_[p])] at hY
    exact hY.scalar (by rw [map_mul, hr, zero_mul])


#print axioms scalar_average
end PrimeTwists.ShaProof.Scalar
