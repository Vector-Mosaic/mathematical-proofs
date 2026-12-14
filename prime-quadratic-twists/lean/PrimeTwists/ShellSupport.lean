module

public import PrimeTwists.LatticeExpansion
public import PrimeTwists.Spectrum

@[expose] public section

/-!
# Support of a periodic weighted lattice theta series

The support test uses the full integral degree before dividing by A.
It depends only on that degree modulo A times the prescription modulus.
-/

namespace PrimeTwists

namespace Prescription

variable {G H : Type*} [Group G] [CommGroup H] [TopologicalSpace G]
variable (D : Prescription G H)

/-- Quadraticity on Frobenius elements extends to every integer coprime
to the modulus by multiplicativity, allowing repeated prime factors. -/
theorem sig_inv {n : ℕ} (hn : n.Coprime D.M) : (D.sig n)⁻¹ = D.sig n := by
  induction n using Nat.recOnMul with
  | zero => exact (D.zero_bad hn).elim
  | one => simp [D.sig_one]
  | prime p hp => rw [← D.good p hp hn, D.self_inv]
  | mul a b ha hb =>
    obtain ⟨ha', hb'⟩ := Nat.coprime_mul_iff_left.mp hn
    rw [D.sig_mul _ _ hn, mul_inv_rev, hb hb', ha ha', mul_comm]

/-- Multiplication by a unit square leaves the prescription unchanged. -/
theorem allowed_sq_mul_iff {d : ℕ} (hd : d.Coprime D.M) (n : ℕ) :
    D.allowed (d ^ 2 * n) ↔ D.allowed n := by
  have hd2 := hd.pow_left 2
  have he : D.sig (d ^ 2) = 1 := by
    rw [sq] at hd2 ⊢
    rw [D.sig_mul _ _ hd2, ← inv_eq_iff_mul_eq_one, D.sig_inv hd]
  constructor
  · rintro ⟨hn, hs⟩
    rw [D.sig_mul _ _ hn, he, one_mul] at hs
    exact ⟨(Nat.coprime_mul_iff_left.mp hn).2, hs⟩
  · rintro ⟨hn, hs⟩
    exact ⟨hd2.mul_left hn, by rw [D.sig_mul _ _ (hd2.mul_left hn), he, one_mul, hs]⟩

/-- For residues, even n = 0 needs no exception because D.M > 1. -/
theorem allowed_of_modEq {n m : ℕ} (hn : D.allowed n) (he : n ≡ m [MOD D.M]) :
    D.allowed m := by
  refine ⟨?_, ?_⟩
  · have hc := hn.1
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hc ⊢
    rwa [show m % D.M = n % D.M from he.symm]
  · rw [← D.mod_sig m, show m % D.M = n % D.M from he.symm, D.mod_sig, hn.2]

/-- Keep the divisibility by A as part of the predicate. -/
def usefulDegree (A r : ℕ) : Prop := ∃ n : ℕ, D.allowed n ∧ r = A * n

theorem usefulDegree_of_modEq {A r s : ℕ} (hA : 0 < A) (hrs : r ≡ s [MOD A * D.M])
    (hr : D.usefulDegree A r) : D.usefulDegree A s := by
  obtain ⟨n, hn, rfl⟩ := hr
  obtain ⟨m, rfl⟩ := (hrs.dvd_iff (dvd_mul_right A D.M)).mp (dvd_mul_right A n)
  exact ⟨m, D.allowed_of_modEq hn (hrs.mul_left_cancel' hA.ne'), rfl⟩

theorem usefulDegree_modEq_iff {A r s : ℕ} (hA : 0 < A) (hrs : r ≡ s [MOD A * D.M]) :
    D.usefulDegree A r ↔ D.usefulDegree A s :=
  ⟨D.usefulDegree_of_modEq hA hrs, D.usefulDegree_of_modEq hA hrs.symm⟩

theorem usefulDegree_sq_mul_iff {A d : ℕ} (hA : 0 < A) (hd : d.Coprime (A * D.M)) (r : ℕ) :
    D.usefulDegree A (d ^ 2 * r) ↔ D.usefulDegree A r := by
  obtain ⟨ha, hm⟩ := Nat.coprime_mul_iff_right.mp hd
  constructor
  · rintro ⟨n, hn, he⟩
    have hdiv : A ∣ d ^ 2 * r := ⟨n, he⟩
    obtain ⟨k, rfl⟩ := (ha.pow_left 2).symm.dvd_of_dvd_mul_left hdiv
    rw [mul_left_comm] at he
    have hk := Nat.eq_of_mul_eq_mul_left hA he
    exact ⟨k, (D.allowed_sq_mul_iff hm k).mp (hk.symm ▸ hn), rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨d ^ 2 * n, (D.allowed_sq_mul_iff hm n).mpr hn, mul_left_comm _ _ _⟩

end Prescription

namespace LatticeTheta

open ZLattice
open scoped Pointwise

variable {G H : Type*} [Group G] [CommGroup H] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] {N : Submodule ℤ E}
  {D : Prescription G H} {A l : ℕ}

/-- The vectors retained in a weighted theta sum have degree A times
an allowed integer. There is no squarefreeness requirement. -/
def useful (D : Prescription G H) (A : ℕ) (x : N) : Prop :=
  D.usefulDegree A (shellIndex x)

theorem useful_iff (x : N) :
    useful D A x ↔ ∃ n : ℕ, D.allowed n ∧ shellIndex x = A * n := Iff.rfl

theorem useful_of_shellIndex {n : ℕ} (hn : D.allowed n) {x : N}
    (hx : shellIndex x = A * n) : useful D A x := ⟨n, hn, hx⟩

theorem not_useful_zero (D : Prescription G H) (hA : 0 < A) :
    ¬ useful D A (0 : N) := by
  rintro ⟨n, hn, hx⟩
  have hz : shellIndex (0 : N) = 0 := by simp [shellIndex]
  exact (Nat.mul_pos hA (D.pos n hn)).ne' (hx.symm.trans hz)

section Scaling

variable [InnerProductSpace ℝ E]

theorem shellIndex_zsmul (hN : IsEven N) (d : ℤ) (x : N) :
    shellIndex (d • x) = d.natAbs ^ 2 * shellIndex x := by
  have hs := norm_sq_shellIndex hN (d • x)
  rw [Submodule.coe_smul_of_tower, norm_zsmul ℝ, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_sq_shellIndex hN] at hs
  have hd : (d.natAbs : ℝ) ^ 2 = (d : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℝ)) (Int.natAbs_sq d)
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [hd]
  linarith only [hs]

/-- Unit scalars preserve the support in both directions. -/
theorem useful_smul_iff (hN : IsEven N) (hA : 0 < A) {d : ℤ}
    (hd : IsCoprime d (↑(A * D.M) : ℤ)) (x : N) :
    useful D A (d • x) ↔ useful D A x := by
  have hcop : d.natAbs.Coprime (A * D.M) := by
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hd
  unfold useful
  rw [shellIndex_zsmul hN, D.usefulDegree_sq_mul_iff hA hcop]

/-- Taking the difference in l times the lattice changes the half squared
norm by l times an integer. Integrality of the polar form retains the
factor l even when l is even. -/
theorem shellIndex_modEq (hN : IsEven N) (x y : N)
    (hxy : (x : E) - y ∈ (l : ℝ) • N) : shellIndex x ≡ shellIndex y [MOD l] := by
  obtain ⟨z, hz, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxy
  obtain ⟨b, hb⟩ := isIntegral_iff.mp hN.isIntegral z hz y y.property
  let z' : N := ⟨z, hz⟩
  have hx : (x : E) = (l : ℝ) • z + (y : E) := sub_eq_iff_eq_add.mp he.symm
  have hs := norm_sq_shellIndex hN x
  have hz' : ‖z‖ ^ 2 = 2 * (shellIndex z' : ℝ) := norm_sq_shellIndex hN z'
  rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hz', real_inner_smul_left, hb, norm_sq_shellIndex hN] at hs
  rw [Nat.modEq_iff_dvd]
  refine ⟨-(l * (shellIndex z' : ℤ) + b), ?_⟩
  apply Int.cast_injective (α := ℝ)
  push_cast
  linarith only [hs]

theorem useful_periodic_iff (hN : IsEven N) (hA : 0 < A) (hl : A * D.M ∣ l)
    (x y : N) (hxy : (x : E) - y ∈ (l : ℝ) • N) :
    useful D A x ↔ useful D A y :=
  D.usefulDegree_modEq_iff hA ((shellIndex_modEq hN x y hxy).of_dvd hl)

/-- Every point of an allowed shell is retained. -/
theorem useful_of_mem_shellIndices [FiniteDimensional ℝ E] (hN : IsEven N)
    {n : ℕ} (hn : D.allowed n) {x : N} (hx : x ∈ shellIndices hN (A * n)) :
    useful D A x := by
  apply useful_of_shellIndex hn
  change x ∈ (shellIndex : N → ℕ) ⁻¹' {A * n}
  rw [shellIndex_fiber hN]
  exact hx

end Scaling

/-- Extension by zero onto the entire lattice. Only values of w at
useful points enter this definition. -/
noncomputable def extendWeight {R : Type*} [Zero R] (D : Prescription G H)
    (A : ℕ) (w : N → R) (x : N) : R := by
  classical
  exact if useful D A x then w x else 0

section Extension

variable {R : Type*} [Zero R] {w : N → R} {x : N}

theorem extendWeight_of_useful (w : N → R) (hx : useful D A x) :
    extendWeight D A w x = w x := by
  simp [extendWeight, hx]

theorem extendWeight_of_not_useful (w : N → R) (hx : ¬ useful D A x) :
    extendWeight D A w x = 0 := by
  simp [extendWeight, hx]

theorem extendWeight_zero (D : Prescription G H) (hA : 0 < A) (w : N → R) :
    extendWeight D A w 0 = 0 :=
  extendWeight_of_not_useful w (not_useful_zero D hA)

theorem map_extendWeight {S : Type*} [Zero S] (D : Prescription G H) (A : ℕ)
    (w : N → R) (f : R → S) (hf : f 0 = 0) (x : N) :
    f (extendWeight D A w x) = extendWeight D A (fun x => f (w x)) x := by
  by_cases hx : useful D A x
  · rw [extendWeight_of_useful w hx, extendWeight_of_useful _ hx]
  · rw [extendWeight_of_not_useful w hx, extendWeight_of_not_useful _ hx, hf]

variable [InnerProductSpace ℝ E]

/-- Periodicity on the useful points suffices on the full lattice. -/
theorem extendWeight_periodic (hN : IsEven N) (hA : 0 < A) (hl : A * D.M ∣ l)
    (hw : ∀ x y : N, useful D A x → useful D A y →
      (x : E) - y ∈ (l : ℝ) • N → w x = w y)
    (x y : N) (hxy : (x : E) - y ∈ (l : ℝ) • N) :
    extendWeight D A w x = extendWeight D A w y := by
  have hs := useful_periodic_iff hN hA hl x y hxy
  by_cases hx : useful D A x
  · rw [extendWeight_of_useful _ hx, extendWeight_of_useful _ (hs.mp hx)]
    exact hw x y hx (hs.mp hx) hxy
  · rw [extendWeight_of_not_useful _ hx, extendWeight_of_not_useful _ (hs.not.mp hx)]

end Extension

variable [InnerProductSpace ℝ E]

/-- On each allowed shell, extension by zero preserves the exact weight sum. -/
theorem shellCoeff_extendWeight {R : Type*} [AddCommMonoid R] [FiniteDimensional ℝ E]
    (hN : IsEven N) (A : ℕ) (w : N → R) {n : ℕ} (hn : D.allowed n) :
    shellCoeff hN (extendWeight D A w) (A * n) = shellCoeff hN w (A * n) := by
  exact Finset.sum_congr rfl fun _ hx =>
    extendWeight_of_useful w (useful_of_mem_shellIndices hN hn hx)

/-- Scalar covariance on useful points extends to all points. The only condition on the
scalar action is that it preserves zero. -/
theorem extendWeight_smul {R U : Type*} [Zero R] [SMulZeroClass U R]
    (hN : IsEven N) (hA : 0 < A) {w : N → R} (u : ℤ → U)
    (hw : ∀ d : ℤ, IsCoprime d (↑(A * D.M) : ℤ) → ∀ x : N,
      useful D A x → w (d • x) = u d • w x)
    (d : ℤ) (hd : IsCoprime d (↑(A * D.M) : ℤ)) (x : N) :
    extendWeight D A w (d • x) = u d • extendWeight D A w x := by
  have hs := useful_smul_iff hN hA hd x
  by_cases hx : useful D A x
  · rw [extendWeight_of_useful _ (hs.mpr hx), extendWeight_of_useful _ hx, hw d hd x hx]
  · rw [extendWeight_of_not_useful _ (hs.not.mpr hx), extendWeight_of_not_useful _ hx, smul_zero]

theorem extendWeight_scalar {R : Type*} [MulZeroClass R] (hN : IsEven N) (hA : 0 < A)
    {w : N → R} (eta : ℤ → R)
    (hw : ∀ d : ℤ, IsCoprime d (↑(A * D.M) : ℤ) → ∀ x : N,
      useful D A x → w (d • x) = eta d * w x)
    (d : ℤ) (hd : IsCoprime d (↑(A * D.M) : ℤ)) (x : N) :
    extendWeight D A w (d • x) = eta d * extendWeight D A w x :=
  extendWeight_smul hN hA eta hw d hd x

section ComplexWeights

variable {R : Type*} [Ring R]

/-- The precise periodicity condition used by supported_modular_with_expansion. -/
theorem periodic_extendWeight_map (σ : R →+* ℂ) (hN : IsEven N) (hA : 0 < A)
    (hl : A * D.M ∣ l) {w : N → R}
    (hw : ∀ x y : N, useful D A x → useful D A y →
      (x : E) - y ∈ (l : ℝ) • N → σ (w x) = σ (w y)) :
    Periodic ((l : ℝ) • N) (fun x => σ (extendWeight D A w x)) := by
  intro x y hxy
  dsimp only
  rw [map_extendWeight D A w σ (map_zero σ), map_extendWeight D A w σ (map_zero σ)]
  exact extendWeight_periodic hN hA hl hw x y hxy

/-- The scalar character identity after complex realization requires no
condition on the discarded point weights. -/
theorem extendWeight_scalar_map (σ : R →+* ℂ) (hN : IsEven N) (hA : 0 < A)
    {w : N → R} (eta : DirichletCharacter ℂ l)
    (hw : ∀ d : ℤ, IsCoprime d (↑(A * D.M) : ℤ) → ∀ x : N,
      useful D A x → σ (w (d • x)) = eta d * σ (w x))
    (d : ℤ) (hd : IsCoprime d (↑(A * D.M) : ℤ)) (x : N) :
    σ (extendWeight D A w (d • x)) = eta d * σ (extendWeight D A w x) := by
  rw [map_extendWeight D A w σ (map_zero σ), map_extendWeight D A w σ (map_zero σ)]
  exact extendWeight_scalar hN hA (fun d => eta d) hw d hd x

end ComplexWeights

end LatticeTheta

#print axioms Prescription.sig_inv
#print axioms Prescription.allowed_sq_mul_iff
#print axioms Prescription.usefulDegree_modEq_iff
#print axioms Prescription.usefulDegree_sq_mul_iff
#print axioms LatticeTheta.shellIndex_zsmul
#print axioms LatticeTheta.shellIndex_modEq
#print axioms LatticeTheta.useful_smul_iff
#print axioms LatticeTheta.useful_periodic_iff
#print axioms LatticeTheta.useful_of_mem_shellIndices
#print axioms LatticeTheta.extendWeight_zero
#print axioms LatticeTheta.shellCoeff_extendWeight
#print axioms LatticeTheta.extendWeight_periodic
#print axioms LatticeTheta.extendWeight_smul
#print axioms LatticeTheta.extendWeight_scalar
#print axioms LatticeTheta.periodic_extendWeight_map
#print axioms LatticeTheta.extendWeight_scalar_map

end PrimeTwists
