import SPACong
noncomputable section
namespace PrimeTwists.ShaProof.Scalar
open Matrix
open scoped Topology
variable {p : ℕ} [Fact p.Prime]

/-- An integral p-adic coordinate is locally constant modulo p^j. -/
theorem locally_constant {X : Type*} [TopologicalSpace X] (j : ℕ) (x : X)
    {f : X → ℤ_[p]} (hf : Continuous f) :
    ∀ᶠ g in 𝓝 x, PadicInt.toZModPow j (f g) = PadicInt.toZModPow j (f x) := by
  let π : ℤ_[p] →+* ZMod (p ^ j) := PadicInt.toZModPow j
  have hk : IsOpen (RingHom.ker π : Set ℤ_[p]) := by
    apply IsLocalRing.isOpen_iff_finite_quotient.mpr
    exact (RingHom.quotientKerEquivRange π).toEquiv.finite_iff.mpr inferInstance
  have hop : IsOpen {g | f g - f x ∈ RingHom.ker π} :=
    hk.preimage (hf.sub continuous_const)
  filter_upwards [hop.mem_nhds (x := x) (by simp)] with g hg
  change π (f g - f x) = 0 at hg
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hg)

theorem same_digit (n : ℕ) {X Y : Mat p} (h : redMat p 1 X = redMat p 1 Y) :
    redMat p (n + 1) (1 + (p : ℤ_[p]) ^ n • X) =
      redMat p (n + 1) (1 + (p : ℤ_[p]) ^ n • Y) := by
  obtain ⟨Z, hZ⟩ := (congr_iff _ _ _).mp h
  refine (congr_iff _ _ _).mpr ⟨Z, ?_⟩
  rw [add_sub_add_left_eq_sub, ← smul_sub, hZ, smul_smul, ← pow_add]

variable {G : Type*} [Group G] (ρ : G →* Mat p)

/-- Leading matrices of image elements in the nth congruence subgroup. -/
def leading (n : ℕ) : Set (MatMod p 1) :=
  {D | ∃ (g : G) (X : Mat p), ρ g = 1 + (p : ℤ_[p]) ^ n • X ∧ redMat p 1 X = D}

theorem leading_step {n : ℕ} (hn : 2 ≤ n) : leading ρ n ⊆ leading ρ (n + 1) := by
  rintro _ ⟨g, X, hg, rfl⟩
  obtain ⟨Y, hY, hred⟩ := pow_digit hn X
  exact ⟨g ^ p, Y, by rw [map_pow, hg, hY], hred⟩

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

/-- An element at level k commutes modulo `p ^ (k+2)` with any element
congruent to the identity modulo p². -/
theorem commute_deep {k : ℕ} {A B : Mat p} (ha : redMat p k A = 1) (hb : redMat p 2 B = 1) :
    Commute (redMat p (k + 2) A) (redMat p (k + 2) B) := by
  obtain ⟨X, rfl⟩ := (at_one _ _).mp ha
  obtain ⟨Y, rfl⟩ := (at_one _ _).mp hb
  rw [map_add, map_add, map_one]
  refine (Commute.one_left _).add_left ((Commute.one_right _).add_right ?_)
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, Nat.add_comm 2 k,
    zero_smul, zero_smul]

/-- An element at level `k + 1` has a pth root modulo the next level
once the leading matrices have stabilized. -/
theorem digit_root {k : ℕ} (hk : 2 ≤ k)
    (he : leading ρ (k + 1) ⊆ leading ρ k) {d : G} (hd : redMat p (k + 1) (ρ d) = 1) :
    ∃ v : G, redMat p k (ρ v) = 1 ∧ redMat p (k + 2) (ρ v ^ p) = redMat p (k + 2) (ρ d) := by
  obtain ⟨Y, hY⟩ := (at_one _ _).mp hd
  obtain ⟨v, X, hX, hXY⟩ := he (show redMat p 1 Y ∈ leading ρ (k + 1) from ⟨d, Y, hY, rfl⟩)
  obtain ⟨Z, hZ, hZX⟩ := pow_digit hk X
  refine ⟨v, (at_one _ _).mpr ⟨X, hX⟩, ?_⟩
  rw [hX, hZ, hY]
  exact same_digit _ (hZX.trans hXY)

/-- Correct the residual error inside the group. The original root and
the correction need only commute after reduction. -/
theorem lift_step {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (he : leading ρ (k + 1) ⊆ leading ρ k) {g h : G}
    (hh : redMat p n (ρ h) = 1)
    (hs : redMat p (k + 1) (ρ h ^ p) = redMat p (k + 1) (ρ g)) :
    ∃ u : G, redMat p n (ρ u) = 1 ∧ redMat p (k + 2) (ρ u ^ p) = redMat p (k + 2) (ρ g) := by
  have hd : redMat p (k + 1) (ρ (g * (h ^ p)⁻¹)) = 1 := by
    rw [map_mul, map_mul, ← hs, ← map_pow ρ h, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one]
  obtain ⟨v, hv, hs'⟩ := digit_root ρ (hn.trans hk) he hd
  have hcomm := commute_deep hv (lower_one hn hh)
  refine ⟨v * h, by rw [map_mul, map_mul, lower_one hk hv, hh, one_mul], ?_⟩
  rw [map_mul ρ, map_pow, map_mul, hcomm.mul_pow,
    ← map_pow (redMat p (k + 2)) (ρ v), ← map_pow (redMat p (k + 2)) (ρ h), hs',
    ← map_pow ρ h, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- The approximate pth roots all lie in the prescribed first
congruence subgroup, independent of the requested precision. -/
theorem approximate {n : ℕ} (hn : 2 ≤ n)
    (he : ∀ k ≥ n, leading ρ (k + 1) ⊆ leading ρ k)
    {g : G} (hg : redMat p (n + 1) (ρ g) = 1) (j : ℕ) :
    ∃ h : G, redMat p n (ρ h) = 1 ∧ redMat p j (ρ h ^ p) = redMat p j (ρ g) := by
  have aux (k : ℕ) (hk : n ≤ k) :
      ∃ h : G, redMat p n (ρ h) = 1 ∧ redMat p (k + 1) (ρ h ^ p) = redMat p (k + 1) (ρ g) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨1, by rw [map_one, map_one], by rw [map_one, one_pow, map_one, hg]⟩
    | succ k hk ih =>
      obtain ⟨h, hh, hs⟩ := ih
      exact lift_step ρ hn hk (he k hk) hh hs
  obtain ⟨h, hh, hs⟩ := aux (j + n) (by omega)
  exact ⟨h, hh, lower (by omega) hs⟩

open Filter Topology

theorem continuous_redMat (n : ℕ) : Continuous (redMat p n) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  exact (locally_constant n x (continuous_id.matrix_elem i j)).mono fun _ h => h.symm

theorem eventual_roots {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* Mat p) (hc : Continuous ρ) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n → ∀ g : G, redMat p (n + 1) (ρ g) = 1 →
      ∃ h : G, redMat p n (ρ h) = 1 ∧ ρ h ^ p = ρ g := by
  obtain ⟨b, hb, he⟩ := stabilizes ρ
  refine ⟨b, fun n hn g hg => ?_⟩
  let s (j : ℕ) : Set G :=
    {h | redMat p n (ρ h) = 1 ∧ redMat p j (ρ h ^ p) = redMat p j (ρ g)}
  have hne (j : ℕ) : (s j).Nonempty :=
    approximate ρ (hb.trans hn) (fun k hk => he k (hn.trans hk)) hg j
  have hclosed (j : ℕ) : IsClosed (s j) :=
    (isClosed_eq ((continuous_redMat n).comp hc) continuous_const).inter
      (isClosed_eq ((continuous_redMat j).comp (hc.pow p)) continuous_const)
  have hnest (j : ℕ) : s (j + 1) ⊆ s j :=
    fun _ h => ⟨h.1, lower (Nat.le_succ j) h.2⟩
  obtain ⟨h, hh⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hnest hne (hclosed 0).isCompact hclosed
  have hs := Set.mem_iInter.mp hh
  refine ⟨h, (hs 0).1, Matrix.ext fun i j => ?_⟩
  exact PadicInt.ext_of_toZModPow.mp fun k => Matrix.ext_iff.mpr (hs k).2 i j


#print axioms eventual_roots
end PrimeTwists.ShaProof.Scalar
