module

public import PrimeTwists.Theta
public import PrimeTwists.TernaryTheta
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic

@[expose] public section

/-!
# Coefficients of weighted lattice theta series times a unary theta series

A shell of index n consists of the lattice points of squared norm 2n.
The weights can already include the restrictions extended by zero.
-/

open Module Matrix.SpecialLinearGroup UpperHalfPlane ZLattice CongruenceSubgroup
open scoped MatrixGroups ModularForm Real UpperHalfPlane Pointwise

namespace PrimeTwists.LatticeTheta

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Submodule ℤ E}

theorem finite_shellSet (hM : IsEven M) (n : ℕ) :
    {x : M | ‖(x : E)‖ ^ 2 = 2 * (n : ℝ)}.Finite := by
  have := hM.discreteTopology
  refine ((finite_shell M (2 * n)).preimage Subtype.val_injective.injOn).subset ?_
  intro x hx
  exact mem_shell.mpr ⟨x.property, hx⟩

/-- The finite set of all lattice points of half squared norm n. -/
def shellIndices (hM : IsEven M) (n : ℕ) : Finset M :=
  (finite_shellSet hM n).toFinset

@[simp] theorem mem_shellIndices (hM : IsEven M) (n : ℕ) (x : M) :
    x ∈ shellIndices hM n ↔ ‖(x : E)‖ ^ 2 = 2 * (n : ℝ) :=
  Set.Finite.mem_toFinset _

/-- Sum the actual weights on a shell, before choosing any complex embedding. -/
def shellCoeff {R : Type*} [AddCommMonoid R] (hM : IsEven M) (w : M → R) (n : ℕ) : R :=
  ∑ x ∈ shellIndices hM n, w x


/-- An additive realization in another coefficient group commutes with shell sums. -/
theorem map_shellCoeff {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (hM : IsEven M) (w : M → R) (n : ℕ) :
    f (shellCoeff hM w n) = shellCoeff hM (fun x => f (w x)) n :=
  map_sum f _ _

/-- A restriction extended by zero is exactly the corresponding filtered sum. -/
theorem shellCoeff_ite {R : Type*} [AddCommMonoid R] (hM : IsEven M)
    (w : M → R) (P : M → Prop) [DecidablePred P] (n : ℕ) :
    shellCoeff hM (fun x => if P x then w x else 0) n =
      ∑ x ∈ (shellIndices hM n).filter P, w x := by
  rw [shellCoeff, Finset.sum_filter]

/-- The integer grading used to collect the analytic series into finite shells. -/
def shellIndex (x : M) : ℕ := ⌊‖(x : E)‖ ^ 2 / 2⌋₊

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem norm_sq_shellIndex (hM : IsEven M) (x : M) :
    ‖(x : E)‖ ^ 2 = 2 * (shellIndex x : ℝ) := by
  obtain ⟨m, hm⟩ := isEven_iff.mp hM _ x.property
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ 2 * m := hm ▸ sq_nonneg _
    exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
  lift m to ℕ using hm0
  rw [shellIndex, hm]
  push_cast
  rw [mul_div_cancel_left₀ _ two_ne_zero, Nat.floor_natCast]

theorem shellIndex_fiber (hM : IsEven M) (n : ℕ) :
    (shellIndex : M → ℕ) ⁻¹' {n} = ↑(shellIndices hM n) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
    mem_shellIndices, norm_sq_shellIndex hM]
  simp

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- Regroup the absolutely convergent weighted lattice sum by half squared norm. -/
theorem hasSum_series (hM : IsEven M) (h : L ≤ M) {w : M → ℂ} (hw : Periodic L w)
    (z : ℍ) :
    HasSum (fun n : ℕ => shellCoeff hM w n * Function.Periodic.qParam 1 z ^ n)
      (series w z) := by
  refine ((summable_series hM h hw z).hasSum.tsum_fiberwise shellIndex).congr_fun fun n => ?_
  rw [shellIndex_fiber hM, Finset.tsum_subtype' (shellIndices hM n)
    (fun x : M => w x * Complex.exp (Real.pi * Complex.I * (‖(x : E)‖ ^ 2 : ℝ) * z)),
    shellCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : 1 * ‖(x : E)‖ ^ 2 = 2 * (n : ℝ) := by
    rw [one_mul, (mem_shellIndices hM n x).mp hx]
  rw [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_pow one_ne_zero he]

/-- The unary exponents are m j², with both signs present. -/
theorem hasSum_unary {m : ℕ} (hm : 0 < m) (z : ℍ) :
    HasSum (fun j : ℤ => Function.Periodic.qParam 1 z ^ (m * j.natAbs ^ 2))
      (unary m z) := by
  refine (summable_unary hm z).hasSum.congr_fun fun j => ?_
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  have hj : (j.natAbs : ℂ) ^ 2 = (j : ℂ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun a : ℤ => (a : ℂ)) (Int.natAbs_sq j)
  push_cast
  rw [hj]
  congr 1
  ring


private def totalIndex (m : ℕ) (v : ℕ × ℤ) : ℕ :=
  v.1 + m * v.2.natAbs ^ 2

/-- In the product, the fibre of degree n is indexed exactly by the signed j
with m j² ≤ n. The equality case retains the constant term of the first factor. -/
private def shiftEquiv {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ↥(thetaIndices m (n + 1)) ≃ ↥(totalIndex m ⁻¹' {n}) where
  toFun j := ⟨(n - m * j.val.natAbs ^ 2, j.val), Nat.sub_add_cancel
    (Nat.lt_succ_iff.mp ((mem_thetaIndices hm _).mp j.property))⟩
  invFun p := ⟨p.val.2, (mem_thetaIndices hm _).mpr (Nat.lt_succ_iff.mpr (by
    have hp : p.val.1 + m * p.val.2.natAbs ^ 2 = n := p.property
    omega))⟩
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change n - m * p.val.2.natAbs ^ 2 = p.val.1
      have hp : p.val.1 + m * p.val.2.natAbs ^ 2 = n := p.property
      omega
    · rfl

/-- Multiply a convergent power series at a point of the upper half-plane by
the unary theta function and collect terms by degree. -/
theorem hasSum_mul_unary {m : ℕ} (hm : 0 < m) {F : ℕ → ℂ} {z : ℍ} {a : ℂ}
    (hF : HasSum (fun n : ℕ => F n * Function.Periodic.qParam 1 z ^ n) a) :
    HasSum (fun n : ℕ => thetaCoeff m F n * Function.Periodic.qParam 1 z ^ n)
      (a * unary m z) := by
  have hU := hasSum_unary hm z
  have hprod := hF.mul hU (hF.summable.norm.mul_norm hU.summable.norm).of_norm
  refine (hprod.tsum_fiberwise (totalIndex m)).congr_fun fun n => ?_
  rw [← (shiftEquiv hm n).tsum_eq, thetaCoeff, Finset.sum_mul,
    ← Finset.tsum_subtype (thetaIndices m (n + 1))
      (fun j => F (n - m * j.natAbs ^ 2) * Function.Periodic.qParam 1 z ^ n)]
  refine tsum_congr fun j => ?_
  change _ = F (n - m * j.val.natAbs ^ 2) *
    Function.Periodic.qParam 1 z ^ (n - m * j.val.natAbs ^ 2) *
    Function.Periodic.qParam 1 z ^ (m * j.val.natAbs ^ 2)
  rw [mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp ((mem_thetaIndices hm _).mp j.property))]

theorem hasSum_series_mul_unary (hM : IsEven M) (h : L ≤ M) {w : M → ℂ} (hw : Periodic L w)
    {m : ℕ} (hm : 0 < m) (z : ℍ) :
    HasSum (fun n : ℕ => thetaCoeff m (shellCoeff hM w) n * Function.Periodic.qParam 1 z ^ n)
      ((series w * unary m) z) :=
  hasSum_mul_unary hm (hasSum_series hM h hw z)


/-- Uniqueness of the expansion at the width-one cusp of an actual modular form. -/
theorem qExpansion_mul_unary {P m : ℕ} {k : ℤ}
    (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) k)
    {f : ℍ → ℂ} {F : ℕ → ℂ} (hW : ⇑W = f * unary m)
    (hf : ∀ z : ℍ, HasSum (fun n : ℕ => F n * Function.Periodic.qParam 1 z ^ n) (f z))
    (hm : 0 < m) (n : ℕ) :
    (qExpansion 1 W).coeff n = thetaCoeff m F n := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := W) (c := thetaCoeff m F)
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map P) ?_ n
  intro z
  rw [hW, Pi.mul_apply]
  exact hasSum_mul_unary hm (hf z)

/-- The n-th Fourier coefficient of the product is the signed sum of the
original weighted shell coefficients, with inclusive indexing at zero. -/
theorem qExpansion_series_mul_unary (hM : IsEven M) (h : L ≤ M) {w : M → ℂ}
    (hw : Periodic L w) {P m : ℕ} (hm : 0 < m)
    (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2) (hW : ⇑W = series w * unary m)
    (n : ℕ) : (qExpansion 1 W).coeff n = thetaCoeff m (shellCoeff hM w) n :=
  qExpansion_mul_unary W hW (hasSum_series hM h hw) hm n

/-- If a condition on degrees is imposed by assigning zero weight to
disallowed points, no averaging or division occurs in its coefficients. -/
theorem shellCoeff_restrict {R : Type*} [AddCommMonoid R] (hM : IsEven M)
    (w : M → R) (S : ℕ → Prop) [DecidablePred S] (n : ℕ) :
    shellCoeff hM (fun x => if S (shellIndex x) then w x else 0) n =
      if S n then shellCoeff hM w n else 0 := by
  have hidx (x : M) (hx : x ∈ shellIndices hM n) : shellIndex x = n := by
    have hmem : x ∈ (shellIndex : M → ℕ) ⁻¹' {n} := by
      rw [shellIndex_fiber hM]
      exact hx
    exact hmem
  rw [shellCoeff]
  split_ifs with hn
  · exact Finset.sum_congr rfl fun x hx => ite_eq_left ((hidx x hx).symm ▸ hn)
  · exact Finset.sum_eq_zero fun x hx => ite_eq_right (by rwa [hidx x hx])

section Family

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {N : ∀ i, Submodule ℤ (V i)}

/-- The coefficients of the finite weighted sum of lattices in §5. Each
lattice may have its own Euclidean space and its own point weights. -/
def weightedShellCoeff {R : Type*} [Semiring R] (hN : ∀ i, IsEven (N i))
    (w : ∀ i, N i → R) (a : ι → R) (n : ℕ) : R :=
  ∑ i, a i * shellCoeff (hN i) (w i) n

theorem map_weightedShellCoeff {R S : Type*} [Semiring R] [Semiring S]
    (σ : R →+* S) (hN : ∀ i, IsEven (N i)) (w : ∀ i, N i → R) (a : ι → R) (n : ℕ) :
    σ (weightedShellCoeff hN w a n) =
      weightedShellCoeff hN (fun i x => σ (w i x)) (fun i => σ (a i)) n := by
  simp only [weightedShellCoeff, shellCoeff, map_sum, map_mul]

/-- Applying a restriction before summation filters the coefficients, including
at nonsquarefree degrees where the definition still counts every vector. -/
theorem weightedShellCoeff_restrict {R : Type*} [Semiring R] (hN : ∀ i, IsEven (N i))
    (w : ∀ i, N i → R) (a : ι → R) (S : ℕ → Prop) [DecidablePred S] (n : ℕ) :
    weightedShellCoeff hN (fun i x => if S (shellIndex x) then w i x else 0) a n =
      if S n then weightedShellCoeff hN w a n else 0 := by
  by_cases hn : S n <;> simp [weightedShellCoeff, shellCoeff_restrict, hn]

variable {K : ∀ i, Submodule ℤ (V i)}
  [∀ i, DiscreteTopology (K i)] [∀ i, IsZLattice ℝ (K i)]

/-- Expand a finite linear combination, allowing different lattices. -/
theorem hasSum_sum_series (hN : ∀ i, IsEven (N i)) (h : ∀ i, K i ≤ N i)
    {w : ∀ i, N i → ℂ} (hw : ∀ i, Periodic (K i) (w i)) (a : ι → ℂ) (z : ℍ) :
    HasSum (fun n : ℕ => weightedShellCoeff hN w a n * Function.Periodic.qParam 1 z ^ n)
      ((∑ i, a i • series (w i)) z) := by
  have hs := hasSum_sum (s := Finset.univ)
    (f := fun i n => a i * (shellCoeff (hN i) (w i) n * Function.Periodic.qParam 1 z ^ n))
    (a := fun i => a i * series (w i) z)
    (fun i _ => (hasSum_series (hN i) (h i) (hw i) z).mul_left (a i))
  simpa only [weightedShellCoeff, Finset.sum_mul, mul_assoc, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using hs

/-- The coefficient formula for the full weighted product at every index. -/
theorem qExpansion_sum_series_mul_unary (hN : ∀ i, IsEven (N i)) (h : ∀ i, K i ≤ N i)
    {w : ∀ i, N i → ℂ} (hw : ∀ i, Periodic (K i) (w i)) (a : ι → ℂ)
    {P m : ℕ} (hm : 0 < m) (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2)
    (hW : ⇑W = (∑ i, a i • series (w i)) * unary m) (n : ℕ) :
    (qExpansion 1 W).coeff n = thetaCoeff m (weightedShellCoeff hN w a) n :=
  qExpansion_mul_unary W hW (hasSum_sum_series hN h hw a) hm n


/-- With integral or algebraic point weights and lattice multipliers, compute
the coefficient entirely in the original ring and only then apply σ. -/
theorem qExpansion_sum_series_mul_unary_map {R : Type*} [Ring R] (σ : R →+* ℂ)
    (hN : ∀ i, IsEven (N i)) (h : ∀ i, K i ≤ N i) (w : ∀ i, N i → R)
    (hw : ∀ i, Periodic (K i) (fun x => σ (w i x))) (a : ι → R)
    {P m : ℕ} (hm : 0 < m) (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2)
    (hW : ⇑W = (∑ i, σ (a i) • series (fun x => σ (w i x))) * unary m) (n : ℕ) :
    (qExpansion 1 W).coeff n = σ (thetaCoeff m (weightedShellCoeff hN w a) n) := by
  rw [qExpansion_sum_series_mul_unary hN h hw (fun i => σ (a i)) hm W hW]
  simp only [thetaCoeff, map_sum, map_weightedShellCoeff]

/-- At the fixed Fourier index An, the coefficient difference is the image
of twice the sum over positive shifts. The identity takes place before
any valuation or congruence is applied. -/
theorem qExpansion_sum_series_mul_unary_sub_at_mul {R : Type*} [Ring R] (σ : R →+* ℂ)
    (hN : ∀ i, IsEven (N i)) (h : ∀ i, K i ≤ N i) (w : ∀ i, N i → R)
    (hw : ∀ i, Periodic (K i) (fun x => σ (w i x))) (a : ι → R)
    {P A D n : ℕ} (hA : 0 < A) (hD : 0 < D) (he : Even D) (ho : Odd n)
    (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2)
    (hW : ⇑W = (∑ i, σ (a i) • series (fun x => σ (w i x))) * unary (A * D)) :
    (qExpansion 1 W).coeff (A * n) - σ (weightedShellCoeff hN w a (A * n)) =
      σ ((2 : ℕ) • ∑ j ∈ (Finset.Icc 1 n).filter (fun j => D * j ^ 2 < n),
        weightedShellCoeff hN w a (A * (n - D * j ^ 2))) := by
  rw [qExpansion_sum_series_mul_unary_map σ hN h w hw a (Nat.mul_pos hA hD) W hW,
    ← map_sub, thetaCoeff_sub_at_mul _ hA hD he ho]

variable [∀ i, DiscreteTopology (N i)] [∀ i, IsZLattice ℝ (N i)]
  {l m P : ℕ}

/-- A single character and the literal shell-sum formula hold simultaneously.
The coefficient ring can be mapped into ℂ after summing. -/
theorem modular_with_expansion {R : Type*} [Ring R] (σ : R →+* ℂ)
    [NeZero l] [NeZero m] (hN : ∀ i, IsEven (N i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
    (hP : ∀ i, level (periodLattice (N i) l m) ∣ P) (hl : l ∣ P) (h2 : Even P)
    (i₀ : ι) (hsq : ∀ i, IsSquare ((gram (N i) : ℚ) / gram (N i₀)))
    (eta : DirichletCharacter ℂ P) (w : ∀ i, N i → R) (a : ι → R)
    (hw : ∀ i, Periodic ((l : ℝ) • N i) (fun x => σ (w i x)))
    (hs : ∀ i (d : ℤ), IsCoprime d P → ∀ x, σ (w i (d • x)) = eta d * σ (w i x)) :
    ∃ (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2) (ξ : DirichletCharacter ℂ P),
      ⇑W = (∑ i, σ (a i) • series (fun x => σ (w i x))) * unary m ∧
      W ∈ TauCeti.modFormCharSpace 2 (MulChar.equivToUnitHom ξ) ∧
      (∀ d : ℤ, IsCoprime d P →
        ξ d = eta d * (TauCeti.kroneckerSym (2 * m * (gram (N i₀) : ℤ)) d : ℂ)) ∧
      ∀ n, (qExpansion 1 W).coeff n = σ (thetaCoeff m (weightedShellCoeff hN w a) n) := by
  obtain ⟨W, ξ, hW, hmem, hξ⟩ := sum_series_mul_unary_modular hN h3 hP hl h2 i₀ hsq eta
    (fun i x => σ (w i x)) (fun i => σ (a i)) hw hs
  exact ⟨W, ξ, hW, hmem, hξ, qExpansion_sum_series_mul_unary_map σ hN
    (fun i => natCast_smul_le (N i) l) w hw a (NeZero.pos m) W hW⟩

/-- At the explicit supported level the weighted ternary product gives an
element of one character subspace. Its Fourier coefficients at every degree
are computed in R before applying σ. -/
theorem supported_modular_with_expansion {R : Type*} [Ring R] (σ : R →+* ℂ)
    [NeZero l] [NeZero m] (hN : ∀ i, IsEven (N i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
    (h2 : 2 ∣ m) (hl : ∀ p : ℕ, p.Prime → p ∣ l → p ∣ m)
    (hG : ∀ i (p : ℕ), p.Prime → p ∣ gram (N i) → p ∣ m)
    (i₀ : ι) (hsq : ∀ i, IsSquare ((gram (N i) : ℚ) / gram (N i₀)))
    (eta : DirichletCharacter ℂ l) (w : ∀ i, N i → R) (a : ι → R)
    (hw : ∀ i, Periodic ((l : ℝ) • N i) (fun x => σ (w i x)))
    (hs : ∀ i (d : ℤ), IsCoprime d m → ∀ x, σ (w i (d • x)) = eta d * σ (w i x)) :
    let P := familyLevel N l m
    0 < P ∧ (∀ p : ℕ, p.Prime → (p ∣ P ↔ p ∣ m)) ∧
    ∃ (ξ : DirichletCharacter ℂ P) (W : TauCeti.modFormCharSpace 2 (MulChar.equivToUnitHom ξ)),
      ⇑W.val = (∑ i, σ (a i) • series (fun x => σ (w i x))) * unary m ∧
      (∀ d : ℤ, IsCoprime d P →
        ξ d = eta d * (TauCeti.kroneckerSym (2 * m * (gram (N i₀) : ℤ)) d : ℂ)) ∧
      ∀ n, (qExpansion 1 W.val).coeff n = σ (thetaCoeff m (weightedShellCoeff hN w a) n) := by
  obtain ⟨hpos, hsupp, W, ξ, hW, hmem, hξ⟩ := supported_modular hN h3 h2 hl hG i₀ hsq eta
    (fun i x => σ (w i x)) (fun i => σ (a i)) hw hs
  exact ⟨hpos, hsupp, ξ, ⟨W, hmem⟩, hW, hξ, qExpansion_sum_series_mul_unary_map σ hN
    (fun i => natCast_smul_le (N i) l) w hw a (NeZero.pos m) W hW⟩

end Family

/-- At a fixed multiple of an odd index, a realization in any further ring
recovers the strict theta sum from the actual modular form. -/
theorem thetaMix_of_qExpansion {R B : Type*} [Ring R] [Ring B]
    {A D n P : ℕ} {χ : (ZMod P)ˣ →* ℂˣ} (σ : R →+* ℂ) (τ : ℂ →+* B)
    {F : ℕ → R} {W : TauCeti.modFormCharSpace 2 χ}
    (hc : ∀ k, (qExpansion 1 W.val).coeff k = σ (thetaCoeff (A * D) F k))
    (hA : 0 < A) (hD : 0 < D) (he : Even D) (ho : Odd n) :
    thetaMix D (fun k => τ (σ (F (A * k)))) n = τ ((qExpansion 1 W.val).coeff (A * n)) := by
  rw [hc, thetaCoeff_at_mul F hA hD he ho]
  simp only [thetaMix, map_sum]


#print axioms shellCoeff_ite
#print axioms hasSum_series
#print axioms hasSum_unary
#print axioms hasSum_mul_unary
#print axioms qExpansion_series_mul_unary
#print axioms weightedShellCoeff_restrict
#print axioms qExpansion_sum_series_mul_unary
#print axioms qExpansion_sum_series_mul_unary_map
#print axioms qExpansion_sum_series_mul_unary_sub_at_mul
#print axioms modular_with_expansion
#print axioms supported_modular_with_expansion
#print axioms thetaMix_of_qExpansion

end
end PrimeTwists.LatticeTheta
