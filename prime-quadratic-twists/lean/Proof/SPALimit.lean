import SPARoots
import SPAAverage
noncomputable section
namespace PrimeTwists.ShaProof.Scalar
open Matrix
open scoped Topology
variable {p : ℕ} [Fact p.Prime]

def off (X : Mat p) : Mat p := X - (X 0 0) • (1:Mat p)

theorem off_congr {n : ℕ} {X : Mat p} {a : ℤ_[p]}
    (h : redMat p n X = redMat p n (a • (1:Mat p))) : redMat p n (off X) = 0 := by
  have h00 := congrArg (fun M : MatMod p n => M 0 0) h
  change PadicInt.toZModPow n (X 0 0) = PadicInt.toZModPow n ((a • (1:Mat p)) 0 0) at h00
  simp at h00
  rw [off, map_sub, sub_eq_zero, h]
  apply Matrix.ext
  intro i j
  change PadicInt.toZModPow n ((a • (1:Mat p)) i j) =
    PadicInt.toZModPow n (((X 0 0) • (1:Mat p)) i j)
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul, h00]

/-- On the second congruence subgroup an integral pth power detects
the original matrix with a loss of at most one digit. -/
theorem pow_recover {n : ℕ} {A B : Mat p} (ha : redMat p 2 A = 1)
    (hb : redMat p 2 B = 1) (he : redMat p (n+1) (A^p) = redMat p (n+1) (B^p)) :
    redMat p n A = redMat p n B := by
  induction n with
  | zero => rw [lower_one (by decide : 0 ≤ 2) ha, lower_one (by decide : 0 ≤ 2) hb]
  | succ n ih =>
    have h := ih (lower (Nat.le_succ _) he)
    have hx := power_first ha hb h p
    rw [map_sub, he, sub_self] at hx
    rw [← sub_eq_zero, ← map_sub]
    exact recover_digit hx.symm

theorem pow_injective {a b : ℤ_[p]} (ha : PadicInt.toZModPow 2 a = 1)
    (hb : PadicInt.toZModPow 2 b = 1) (he : a^p = b^p) : a = b := by
  have ha' : redMat p 2 (a • (1 : Mat p)) = 1 := by rw [redMat_smul, ha, map_one, one_smul]
  have hb' : redMat p 2 (b • (1 : Mat p)) = 1 := by rw [redMat_smul, hb, map_one, one_smul]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have h := pow_recover (n:=n) ha' hb' (by rw [smul_pow, smul_pow, he])
  rw [redMat_smul, redMat_smul, map_one] at h
  simpa using Matrix.ext_iff.mpr h 0 0

theorem pow_prime_injective {a b : ℤ_[p]} (ha : PadicInt.toZModPow 2 a = 1)
    (hb : PadicInt.toZModPow 2 b = 1) (t : ℕ) (he : a^(p^t) = b^(p^t)) : a = b := by
  induction t with
  | zero => simpa using he
  | succ t ih =>
    rw [pow_succ, pow_mul, pow_mul] at he
    exact ih (pow_injective (by rw [map_pow, ha, one_pow]) (by rw [map_pow, hb, one_pow]) he)

/-- The same one-digit loss holds on passage to the quotient by scalars.
Compare a matrix to the scalar whose first entry agrees exactly. -/
theorem off_root {n : ℕ} {X : Mat p} (hx : redMat p 2 X = 1)
    (h : redMat p (n+1) (off (X^p)) = 0) : redMat p n (off X) = 0 := by
  have h00 : PadicInt.toZModPow 2 (X 0 0) = 1 := by
    change redMat p 2 X 0 0 = 1
    rw [hx, Matrix.one_apply_eq]
  let B : Mat p := X 0 0 • (1 : Mat p)
  have hb : redMat p 2 B = 1 := by unfold B; rw [redMat_smul, h00, map_one, one_smul]
  induction n with
  | zero =>
    rw [off, map_sub, sub_eq_zero]
    exact lower (by decide : 0 ≤ 2) (hx.trans hb.symm)
  | succ n ih =>
    have hh := ih (lower (Nat.le_succ _) (h.trans (map_zero _).symm) |>.trans (map_zero _))
    rw [off, map_sub, sub_eq_zero] at hh h
    have hc := power_first hx hb hh p
    have hB : B ^ p = (X 0 0)^p • (1 : Mat p) := by simp [B, smul_pow]
    have hs : redMat p (n+2) ((p:ℤ_[p]) • off X) = redMat p (n+2)
        (((X^p) 0 0 - (X 0 0)^p) • (1 : Mat p)) := by
      rw [off, ← hc, hB, map_sub, h, sub_smul, map_sub]
    have hd := off_congr hs
    have he : off X 0 0 = 0 := by simp [off]
    rw [off, Matrix.smul_apply, he, smul_zero, _root_.zero_smul, sub_zero] at hd
    exact recover_digit hd

theorem det_congr {n : ℕ} {X : Mat p} (h : redMat p n X = 1) :
    PadicInt.toZModPow n X.det = 1 := by
  rw [RingHom.map_det]
  exact (congrArg Matrix.det h).trans Matrix.det_one

theorem pow_depth {b : ℕ} (hb : 2 ≤ b) {X : Mat p} (hx : redMat p b X = 1) (n : ℕ) :
    redMat p (b + n) (X ^ (p ^ n)) = 1 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, pow_mul, ← Nat.add_assoc]
    obtain ⟨Y, he⟩ := (at_one _ _).mp ih
    rw [he]
    obtain ⟨Z, hZ, _⟩ := pow_digit (show 2 ≤ b + n by omega) Y
    exact (at_one _ _).mpr ⟨Z, hZ⟩

theorem peel {X : Mat p} (hx : redMat p 2 X = 1) (n t : ℕ)
    (h : redMat p (n+t) (off (X^(p^t))) = 0) : redMat p n (off X) = 0 := by
  induction t generalizing n X with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ', pow_mul, show n+t.succ=n+1+t by omega] at h
    exact off_root hx (ih (by rw [map_pow, hx, one_pow]) (n+1) h)

variable {G : Type*} [Group G] (ρ : G →* Mat p)

theorem iter_roots {b : ℕ} (hs : ∀ n : ℕ, b ≤ n → ∀ g : G, redMat p (n+1) (ρ g) = 1 →
    ∃ h : G, redMat p n (ρ h) = 1 ∧ ρ h ^ p = ρ g)
    (t : ℕ) (g : G) (hg : redMat p (b+t) (ρ g) = 1) :
    ∃ h : G, redMat p b (ρ h) = 1 ∧ ρ h ^ (p^t) = ρ g := by
  induction t generalizing g with
  | zero => exact ⟨g,hg,by simp⟩
  | succ t ih =>
    obtain ⟨v,hv,he⟩ := hs (b+t) (by omega) g hg
    obtain ⟨h,hh,eh⟩ := ih v hv
    exact ⟨h,hh,by rw [pow_succ, pow_mul, eh, he]⟩

open Filter Topology

theorem exists_scalar [TopologicalSpace G] [CompactSpace G]
    (hc : Continuous ρ) (k : ℕ)
    (hk : ∀ j : ℕ, ∃ z : G, redMat p j (off (ρ z)) = 0 ∧
      PadicInt.toZModPow k (ρ z).det ≠ 1) :
    ∃ z : G, ∃ u : ℤ_[p], u ≠ 1 ∧ ρ z = u • (1:Mat p) := by
  let s (j : ℕ) : Set G :=
    {z | redMat p j (off (ρ z)) = 0 ∧ PadicInt.toZModPow k (ρ z).det ≠ 1}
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
      ((isOpen_discrete ({1} : Set (ZMod (p^k)))).preimage hcont).isClosed_compl
  have hnest (j : ℕ) : s (j+1) ⊆ s j := by
    intro z hz
    refine ⟨?_,hz.2⟩
    rw [← map_zero (redMat p j)]
    exact lower (Nat.le_succ j) (hz.1.trans (map_zero _).symm)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hnest hne (hclosed 0).isCompact hclosed
  have hs := Set.mem_iInter.mp hz
  have he : ρ z = (ρ z) 0 0 • (1:Mat p) := by
    apply sub_eq_zero.mp
    change off (ρ z) = 0
    apply Matrix.ext
    intro i j
    exact PadicInt.ext_of_toZModPow.mp fun t =>
      Matrix.ext_iff.mpr ((hs t).1.trans (map_zero (redMat p t)).symm) i j
  refine ⟨z, (ρ z) 0 0, ?_, he⟩
  intro h
  rw [h, one_smul] at he
  exact (hs 0).2 (by rw [he, det_one, map_one])


#print axioms pow_prime_injective
#print axioms off_root
#print axioms exists_scalar
end PrimeTwists.ShaProof.Scalar
