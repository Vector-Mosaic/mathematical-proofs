module

public import PrimeTwists.ScalarRoots

@[expose] public section

/-!
# Recovering an actual homothety from matrices approaching scalars

In the neighbourhood of the identity modulo four, squaring increases
the precision of being scalar by exactly one bit. Taking an exact square
root inside the image therefore loses at most one bit. This allows us
to keep a fixed determinant separation from the identity.
-/

noncomputable section
namespace PrimeTwists.Kummer
namespace ScalarLimit
open Matrix ScalarRoots
open scoped Topology

def off (X : Mat) : Mat := X - (X 0 0) • (1:Mat)

theorem off_sq (X : Mat) : off (X ^ 2) = X.trace • off X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [off, trace, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem off_congr {n : ℕ} {X : Mat} {a : ℤ_[2]}
    (h : redMat n X = redMat n (a • (1:Mat))) : redMat n (off X) = 0 := by
  have h00 := congrArg (fun M : MatMod n => M 0 0) h
  change PadicInt.toZModPow n (X 0 0) = PadicInt.toZModPow n ((a • (1:Mat)) 0 0) at h00
  simp at h00
  rw [off, map_sub, sub_eq_zero, h]
  apply Matrix.ext
  intro i j
  change PadicInt.toZModPow n ((a • (1:Mat)) i j) =
    PadicInt.toZModPow n (((X 0 0) • (1:Mat)) i j)
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, h00]

theorem trace_exact {X : Mat} (h : redMat 2 X = 1) :
    ∃ u : ℤ_[2], IsUnit u ∧ X.trace = 2 * u := by
  obtain ⟨A,rfl⟩ := (at_one 2 X).mp h
  refine ⟨1 + 2 * A.trace, ?_, ?_⟩
  · have ht : ¬IsUnit (2:ℤ_[2]) := by simpa using (PadicInt.prime_p (p:=2)).not_isUnit
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one
      (show 1 + 2 * A.trace + 2 * (-A.trace) = 1 by ring)).resolve_right
      (fun h => ht (isUnit_of_mul_isUnit_left h))
  · rw [trace_add, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring

theorem off_root {n : ℕ} {X : Mat} (hx : redMat 2 X = 1)
    (h : redMat (n+1) (off (X^2)) = 0) : redMat n (off X) = 0 := by
  obtain ⟨u, hu, he⟩ := trace_exact hx
  rw [off_sq, he, ← map_zero (redMat (n+1))] at h
  obtain ⟨Y, hy⟩ := (congr_iff _ _ _).mp h
  rw [sub_zero, pow_succ', mul_smul, mul_smul] at hy
  rw [← map_zero (redMat n)]
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  refine (congr_iff _ _ _).mpr ⟨v • Y, ?_⟩
  have hcan : u • off X = (2 : ℤ_[2]) ^ n • Y := by
    apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ (two_ne_zero : (2:ℤ_[2]) ≠ 0)
    exact congrArg (fun M : Mat => M i j) hy
  rw [sub_zero, smul_comm, ← hcan, smul_smul, mul_comm v, hv, one_smul]

theorem det_congr {n : ℕ} {X : Mat} (h : redMat n X = 1) :
    PadicInt.toZModPow n X.det = 1 := by
  rw [RingHom.map_det]
  exact (congrArg Matrix.det h).trans Matrix.det_one

theorem square_depth {b : ℕ} (hb : 2 ≤ b) {X : Mat} (hx : redMat b X = 1) (n : ℕ) :
    redMat (b + n) (X ^ (2 ^ n)) = 1 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_mul, ← Nat.add_assoc]
    obtain ⟨Y, he⟩ := (at_one _ _).mp ih
    rw [he]
    obtain ⟨Z, hZ, _⟩ := square_digit (show 2 ≤ b + n by omega) Y
    exact (at_one _ _).mpr ⟨Z, hZ⟩

theorem peel {X : Mat} (hx : redMat 2 X = 1) (n t : ℕ)
    (h : redMat (n+t) (off (X^(2^t))) = 0) : redMat n (off X) = 0 := by
  induction t generalizing n X with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', pow_mul, show n+t.succ=n+1+t by omega] at h
    exact off_root hx (ih (by rw [map_pow, hx, one_pow]) (n+1) h)

variable {G : Type*} [Group G] (ρ : G →* Mat)

theorem iter_roots {b : ℕ} (hs : ∀ n : ℕ, b ≤ n → ∀ g : G, redMat (n+1) (ρ g) = 1 →
    ∃ h : G, redMat n (ρ h) = 1 ∧ ρ h ^ 2 = ρ g)
    (t : ℕ) (g : G) (hg : redMat (b+t) (ρ g) = 1) :
    ∃ h : G, redMat b (ρ h) = 1 ∧ ρ h ^ (2^t) = ρ g := by
  induction t generalizing g with
  | zero => exact ⟨g,hg,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv,he⟩ := hs (b+t) (by omega) g hg
    obtain ⟨h,hh,eh⟩ := ih v hv
    exact ⟨h,hh,by rw [pow_succ, pow_mul, eh, he]⟩

open Filter Topology

theorem exists_scalar [TopologicalSpace G] [CompactSpace G]
    (hc : Continuous ρ) (k : ℕ)
    (hk : ∀ j : ℕ, ∃ z : G, redMat j (off (ρ z)) = 0 ∧
      PadicInt.toZModPow k (ρ z).det ≠ 1) :
    ∃ z : G, ∃ u : ℤ_[2], u ≠ 1 ∧ ρ z = u • (1:Mat) := by
  let s (j : ℕ) : Set G :=
    {z | redMat j (off (ρ z)) = 0 ∧ PadicInt.toZModPow k (ρ z).det ≠ 1}
  have hne (j : ℕ) : (s j).Nonempty := hk j
  have hcont : Continuous (fun z : G => PadicInt.toZModPow k (ρ z).det) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_const_nhds.congr'
    exact (locally_constant k x hc.matrix_det).mono fun _ h => h.symm
  have hoff : Continuous (fun z : G => off (ρ z)) :=
    hc.sub ((hc.matrix_elem 0 0).smul continuous_const)
  have hclosed (j : ℕ) : IsClosed (s j) :=
    (isClosed_eq ((continuous_redMat j).comp hoff) continuous_const).inter
      ((isOpen_discrete ({1} : Set (ZMod (2^k)))).preimage hcont).isClosed_compl
  have hnest (j : ℕ) : s (j+1) ⊆ s j := by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [← map_zero (redMat j)]
    exact lower (Nat.le_succ j) (hz.1.trans (map_zero _).symm)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hnest hne (hclosed 0).isCompact hclosed
  have hs := Set.mem_iInter.mp hz
  have he : ρ z = (ρ z) 0 0 • (1:Mat) := by
    apply sub_eq_zero.mp
    change off (ρ z) = 0
    apply Matrix.ext
    intro i j
    exact PadicInt.ext_of_toZModPow.mp fun t =>
      Matrix.ext_iff.mpr ((hs t).1.trans (map_zero (redMat t)).symm) i j
  refine ⟨z, (ρ z) 0 0, ?_, he⟩
  intro h
  rw [h, one_smul] at he
  exact (hs 0).2 (by rw [he, det_one, map_one])

#print axioms peel
#print axioms iter_roots
#print axioms exists_scalar
#print axioms off_sq
#print axioms off_root
#print axioms square_depth
end ScalarLimit
end PrimeTwists.Kummer
