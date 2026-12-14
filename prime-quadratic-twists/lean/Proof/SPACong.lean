import PrimeTwists.ScalarAverage
noncomputable section
namespace PrimeTwists.ShaProof.Scalar
open Matrix
open scoped Topology
variable {p : ℕ} [Fact p.Prime]

abbrev Mat (p : ℕ) [Fact p.Prime] := Matrix (Fin 2) (Fin 2) ℤ_[p]
abbrev MatMod (p n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod (p^n))
def redMat (p : ℕ) [Fact p.Prime] (n : ℕ) : Mat p →+* MatMod p n :=
  (PadicInt.toZModPow n).mapMatrix

theorem congr_iff (n : ℕ) (A B : Mat p) :
    redMat p n A = redMat p n B ↔ ∃ X : Mat p, A - B = (p : ℤ_[p]) ^ n • X := by
  rw [← sub_eq_zero, ← map_sub]
  have hentry (C : Mat p) (i j : Fin 2) :
      redMat p n C i j = 0 ↔ (p : ℤ_[p]) ^ n ∣ C i j := by
    change PadicInt.toZModPow n (C i j) = 0 ↔ _
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hd (i j : Fin 2) : (p : ℤ_[p]) ^ n ∣ (A - B) i j :=
      (hentry _ _ _).mp (by rw [h]; rfl)
    choose f hf using hd
    exact ⟨Matrix.of f, Matrix.ext fun i j => hf i j⟩
  · rintro ⟨X, hX⟩
    exact Matrix.ext fun i j => (hentry _ _ _).mpr ⟨X i j, by rw [hX]; rfl⟩

theorem at_one (n : ℕ) (A : Mat p) :
    redMat p n A = 1 ↔ ∃ X : Mat p, A = 1 + (p : ℤ_[p]) ^ n • X := by
  rw [← map_one (redMat p n), congr_iff]
  exact exists_congr fun _ => sub_eq_iff_eq_add'

theorem lower {m n : ℕ} (hmn : m ≤ n) {A B : Mat p}
    (h : redMat p n A = redMat p n B) : redMat p m A = redMat p m B := by
  obtain ⟨X, hX⟩ := (congr_iff _ _ _).mp h
  refine (congr_iff _ _ _).mpr ⟨(p : ℤ_[p]) ^ (n - m) • X, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hmn, hX]

theorem lower_one {m n : ℕ} (hmn : m ≤ n) {A : Mat p} (h : redMat p n A = 1) :
    redMat p m A = 1 := by
  rw [← map_one (redMat p n)] at h
  rw [← map_one (redMat p m)]
  exact lower hmn h

theorem zero_smul (n : ℕ) (X : Mat p) : redMat p n ((p : ℤ_[p]) ^ n • X) = 0 := by
  rw [← map_zero (redMat p n), congr_iff]
  exact ⟨X, sub_zero _⟩

theorem deep_mul {k l : ℕ} {X Y : Mat p} (hx : redMat p k X = 0) (hy : redMat p l Y = 0) :
    redMat p (k+l) (X*Y) = 0 := by
  rw [← map_zero (redMat p k), congr_iff, sub_zero] at hx
  rw [← map_zero (redMat p l), congr_iff, sub_zero] at hy
  obtain ⟨U,rfl⟩ := hx
  obtain ⟨V,rfl⟩ := hy
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, zero_smul]

/-- Linearize a difference of powers near the identity, with no coprimality
condition on the exponent. Both matrices are close to the identity modulo p². -/
theorem power_first {k : ℕ} {A B : Mat p} (ha : redMat p 2 A = 1)
    (hb : redMat p 2 B = 1) (h : redMat p k A = redMat p k B) (r : ℕ) :
    redMat p (k+2) (A^r - B^r) = redMat p (k+2) ((r:ℤ_[p]) • (A-B)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ := deep_mul (show redMat p k (A^r - B^r) = 0 by simp only [map_sub,map_pow,h,sub_self])
      (show redMat p 2 (A-1) = 0 by rw [map_sub,ha,map_one,sub_self])
    have h₂ := deep_mul (show redMat p 2 (B^r - 1) = 0 by rw [map_sub,map_pow,hb,one_pow,map_one,sub_self])
      (show redMat p k (A-B) = 0 by rw [map_sub,h,sub_self])
    rw [Nat.add_comm 2 k] at h₂
    have he : A^(r+1) - B^(r+1) = (A^r - B^r) + (A-B) +
        (A^r - B^r)*(A-1) + (B^r - 1)*(A-B) := by
      rw [pow_succ, pow_succ, sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, one_mul,
        mul_one, mul_one]
      abel
    rw [he, map_add, map_add, map_add, h₁, h₂, add_zero, add_zero, ih,
      Nat.cast_succ, add_smul, one_smul, map_add]

theorem recover_digit {k : ℕ} {X : Mat p} (h : redMat p (k+1) ((p:ℤ_[p]) • X) = 0) :
    redMat p k X = 0 := by
  rw [← map_zero (redMat p (k+1)), congr_iff, sub_zero] at h
  obtain ⟨Y,hY⟩ := h
  rw [pow_succ',mul_smul] at hY
  rw [← map_zero (redMat p k), congr_iff, sub_zero]
  refine ⟨Y, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero : (p:ℤ_[p]) ≠ 0) ?_⟩
  exact congrArg (fun A : Mat p => A i j) hY

theorem pow_digit {n : ℕ} (hn : 2 ≤ n) (X : Mat p) :
    ∃ Y : Mat p, (1 + (p : ℤ_[p]) ^ n • X) ^ p = 1 + (p : ℤ_[p]) ^ (n + 1) • Y ∧
      redMat p 1 Y = redMat p 1 X := by
  let A := 1 + (p : ℤ_[p]) ^ n • X
  have hA : redMat p n A = 1 := (at_one _ _).mpr ⟨X, rfl⟩
  have he := power_first (lower_one hn hA) (map_one _) (hA.trans (map_one _).symm) p
  rw [one_pow, show A - 1 = (p:ℤ_[p])^n • X by simp [A], smul_smul, ← pow_succ'] at he
  obtain ⟨Z,hZ⟩ := (congr_iff _ _ _).mp he
  refine ⟨X + (p:ℤ_[p]) • Z, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add'] at hZ
    rw [hZ, smul_add, smul_smul, ← pow_succ, add_comm ((p:ℤ_[p]) ^ (n+2) • Z)]
  · rw [map_add, show redMat p 1 ((p:ℤ_[p]) • Z) = 0 by simpa using zero_smul 1 Z, add_zero]

#print axioms pow_digit
end PrimeTwists.ShaProof.Scalar
