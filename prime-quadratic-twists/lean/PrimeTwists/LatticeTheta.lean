module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.PrincipalCongruence
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.CosetSplitting
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.PrincipalCongruence
import all TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup

@[expose] public section

/-!
# Periodic theta series of even lattices

For an even lattice M containing a full sublattice L, the weighted theta
series on M splits as a finite sum over the isotropic subgroup M/L of
the discriminant group of L. The normalisation is Q(x) = ‖x‖²/2.

We apply TauCeti's Poisson and Gauss sum formula for one coset, compare the
scalar at i with its Hecke–Schoeneberg theorem, then reindex by the upper
left entry of the matrix. The lower right entry is the inverse on M/L,
which determines the direction of the character in `weighted_slash`.

`periodic_modular` proves, for each k with rank 2k, membership in the
weight-k character space on Γ₀(P) at any multiple P of the level of L.
The resulting character is eta times the lattice character, evaluated
on units in `character_apply`. The hypotheses concern the lattices, the
period of the weight and its scalar law. Holomorphy and boundedness at
all cusps follow from the corresponding coset theta results.
-/

open Module Matrix.SpecialLinearGroup UpperHalfPlane ZLattice CongruenceSubgroup
open scoped MatrixGroups ModularForm Real UpperHalfPlane Pointwise

namespace PrimeTwists.LatticeTheta

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {k P : ℕ}

/-- The explicit Gauss factor for each isotropic coset is the same scalar as
for the zero coset. The comparison at i is legitimate since Θ_L(i) ≠ 0. -/
theorem class_slash_pos (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (δ : DiscriminantGroup L) (hδ : hL.discriminantQuadraticChar δ = 1)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma0 (level L)) (hc : 0 < A 1 0) :
    thetaCosetClass L δ ∣[(k : ℤ)] A =
      hL.thetaCharacter ⟨k, by omega⟩ (A 1 1 : ℤ) • thetaCosetClass L (A 0 0 • δ) := by
  borelize E
  obtain ⟨c, he⟩ := Int.eq_ofNat_of_zero_le hc.le
  have : NeZero c := ⟨by omega⟩
  have hN : level L ∣ c := by
    have h := mem_Gamma0_iff_dvd.mp hA
    rw [he] at h
    exact_mod_cast h
  have hscalar := (hL.thetaSeries_slash_eq_gaussSum_smul hk A he hN).symm.trans
    (hL.thetaSeries_slash_of_mem_Gamma0 hk hA)
  have hn := thetaSeries_ne_zero_of_re_eq_zero L UpperHalfPlane.I_re
  have hs := mul_right_cancel₀ hn (congrFun hscalar UpperHalfPlane.I)
  induction δ using Submodule.Quotient.induction_on with
  | H x =>
    rw [thetaCosetClass_mk, ← Submodule.Quotient.mk_smul, thetaCosetClass_mk,
      Submodule.coe_smul_of_tower, hL.thetaCoset_slash_eq_gaussSum_smul hk A he hN x, hs]
    have heq : Complex.exp (2 * Real.pi * Complex.I *
        ((A 0 0 * A 0 1 * ‖(x : E)‖ ^ 2 / 2 : ℝ) : ℂ)) =
        hL.discriminantQuadraticChar (Submodule.Quotient.mk x) ^ (A 0 0 * A 0 1) := by
      rw [hL.discriminantQuadraticChar_mk, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [heq, hδ, one_zpow, mul_one]

/-- Transformation of one isotropic discriminant class, including c ≤ 0. -/
theorem class_slash (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (δ : DiscriminantGroup L) (hδ : hL.discriminantQuadraticChar δ = 1)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma0 (level L)) :
    thetaCosetClass L δ ∣[(k : ℤ)] A =
      hL.thetaCharacter ⟨k, by omega⟩ (A 1 1 : ℤ) • thetaCosetClass L (A 0 0 • δ) := by
  let χ := hL.thetaCharacter ⟨k, by omega⟩
  have hneg (B : SL(2, ℤ)) (hB : thetaCosetClass L δ ∣[(k : ℤ)] (-B) =
      χ ((-B) 1 1 : ℤ) • thetaCosetClass L ((-B) 0 0 • δ)) :
      thetaCosetClass L δ ∣[(k : ℤ)] B =
        χ (B 1 1 : ℤ) • thetaCosetClass L (B 0 0 • δ) := by
    have hn : χ ((-B) 1 1 : ℤ) = (-1 : ℂ) ^ (k : ℤ) * χ (B 1 1 : ℤ) := by
      rw [zpow_natCast, ← hL.thetaCharacter_neg_one ⟨k, by omega⟩ hk]
      change χ _ = χ _ * χ _
      rw [← map_mul, neg_one_mul]
      simp [coe_neg]
    rw [TauCeti.ModularForm.SL_slash_neg, hn, mul_smul] at hB
    simp only [coe_neg, Matrix.neg_apply, neg_zsmul, thetaCosetClass_neg] at hB
    exact (smul_right_inj (zpow_ne_zero (k : ℤ) (by norm_num : (-1 : ℂ) ≠ 0))).mp hB
  rcases lt_trichotomy 0 (A 1 0) with hc | hc | hc
  · exact class_slash_pos hL hk δ hδ hA hc
  · have hT (n : ℤ) : thetaCosetClass L δ ∣[(k : ℤ)] (ModularGroup.T ^ n) =
        thetaCosetClass L δ := by
      rw [hL.thetaCosetClass_slash_T_zpow, hδ, one_zpow, one_smul]
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc.symm with h | h
    · rw [h, hT]
      simp [ModularGroup.coe_T_zpow]
    · apply hneg
      rw [h, neg_neg, hT]
      simp [ModularGroup.coe_T_zpow]
  · apply hneg
    exact class_slash_pos hL hk δ hδ (by simpa [Gamma0_mem] using hA)
      (by simpa using neg_pos.mpr hc)

/-- The downstairs character. The induction along `level L ∣ P` takes
care of units at any extra primes of P. -/
def character (hL : IsEven L) (hk : finrank ℝ E = 2 * k) (hP : level L ∣ P)
    (eta : DirichletCharacter ℂ P) : DirichletCharacter ℂ P :=
  eta * DirichletCharacter.changeLevel hP (hL.thetaCharacter ⟨k, by omega⟩)

theorem character_apply (hL : IsEven L) (hk : finrank ℝ E = 2 * k) (hP : level L ∣ P)
    (eta : DirichletCharacter ℂ P) {d : ℤ} (hd : IsCoprime d P) :
    character hL hk hP eta d = eta d * (TauCeti.kroneckerSym (signedDiscr L) d : ℂ) := by
  rw [character, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd]
  exact congrArg (eta d * ·) (hL.thetaCharacter_intCast ⟨k, by omega⟩
    (hd.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hP)))

section Finite

variable {H : Type*} [AddCommGroup H]

omit [IsZLattice ℝ L] in
/-- Multiplication by a has inverse d on each subgroup of the discriminant
group. The injective parameterisation permits use of a concrete quotient. -/
theorem diagonal_inverse (φ : H →+ DiscriminantGroup L) (hinj : Function.Injective φ)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma0 (level L)) (x : H) :
    A 0 0 • A 1 1 • x = x := by
  have he : level L • φ x = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp exponent_discriminantGroup_dvd_level _
  obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hA
  have hz : A 1 0 • φ x = 0 := by
    rw [ht, mul_comm, mul_smul, natCast_zsmul, he, smul_zero]
  apply hinj
  rw [map_zsmul, map_zsmul, ← mul_smul, sub_eq_iff_eq_add.mp A.fin_two_mul_sub_mul_eq_one,
    add_smul, one_smul, mul_smul, hz, smul_zero, add_zero]

variable [Fintype H]

/-- The weighted finite sum of coset theta functions. -/
def weighted (φ : H →+ DiscriminantGroup L) (w : H → ℂ) : ℍ → ℂ :=
  ∑ x, w x • thetaCosetClass L (φ x)

/-- Reindex the transformed class by a, so the weight is evaluated at
d times the new variable. In particular eta occurs without inversion. -/
theorem weighted_slash (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hP : level L ∣ P) (eta : DirichletCharacter ℂ P)
    (φ : H →+ DiscriminantGroup L) (hinj : Function.Injective φ)
    (his : ∀ x, hL.discriminantQuadraticChar (φ x) = 1)
    (w : H → ℂ) (hw : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma0 P) :
    weighted φ w ∣[(k : ℤ)] A = character hL hk hP eta (A 1 1 : ℤ) • weighted φ w := by
  have hAL : A ∈ Gamma0 (level L) := Gamma0_le_Gamma0_of_dvd hP hA
  have hd : IsCoprime (A 1 1) P :=
    (A.isCoprime_row 1).symm.of_isCoprime_of_dvd_right (mem_Gamma0_iff_dvd.mp hA)
  let e : Equiv.Perm H :=
    { toFun := fun x => A 0 0 • x
      invFun := fun x => A 1 1 • x
      left_inv := by
        intro x
        change A 1 1 • A 0 0 • x = x
        rw [smul_comm, diagonal_inverse φ hinj hAL]
      right_inv := diagonal_inverse φ hinj hAL }
  rw [weighted, SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hxe : A 1 1 • e x = x := e.left_inv x
  have hw' := hw (A 1 1) hd (e x)
  rw [hxe] at hw'
  have he : φ (e x) = A 0 0 • φ x := map_zsmul _ _ _
  rw [ModularForm.SL_smul_slash, class_slash hL hk _ (his x) hAL, he, hw',
    character, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The weighted theta series as a genuine modular form. The analytic
conditions are inherited termwise from the lattice coset theta functions. -/
def weightedForm (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hP : level L ∣ P) (eta : DirichletCharacter ℂ P)
    (φ : H →+ DiscriminantGroup L) (hinj : Function.Injective φ)
    (his : ∀ x, hL.discriminantQuadraticChar (φ x) = 1)
    (w : H → ℂ) (hw : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x) :
    ModularForm ((Gamma1 P).map (mapGL ℝ)) k where
  toFun := weighted φ w
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    rw [← coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      weighted_slash hL hk hP eta φ hinj his w hw (Gamma1_in_Gamma0 P hA),
      (mem_Gamma1_iff.mp hA).2, map_one, one_smul]
  holo' := by
    unfold weighted
    refine MDifferentiable.sum fun x _ => MDifferentiable.const_smul _ ?_
    exact (thetaCosetForm hL hk (φ x)).holo'
  bdd_at_cusps' hc := by
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
    intro A _
    rw [weighted, SlashAction.sum_slash]
    refine (Filter.boundedFilterSubmodule ℂ atImInfty).sum_mem fun x _ => ?_
    rw [ModularForm.SL_smul_slash]
    apply (Filter.boundedFilterSubmodule ℂ atImInfty).smul_mem
    generalize φ x = δ
    induction δ using Submodule.Quotient.induction_on with
    | H y => exact hL.isBoundedAtImInfty_thetaCoset_slash hk y.2 A

/-- The weighted form has character eta times the lattice character in
the usual diamond eigenspace. -/
theorem weightedForm_mem (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hP : level L ∣ P) (eta : DirichletCharacter ℂ P)
    (φ : H →+ DiscriminantGroup L) (hinj : Function.Injective φ)
    (his : ∀ x, hL.discriminantQuadraticChar (φ x) = 1)
    (w : H → ℂ) (hw : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x) :
    weightedForm hL hk hP eta φ hinj his w hw ∈
      TauCeti.modFormCharSpace k (MulChar.equivToUnitHom (character hL hk hP eta)) := by
  apply (TauCeti.mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
  intro A
  simpa only [MulChar.coe_equivToUnitHom, MonoidHom.coe_toHomUnits,
    Gamma0Map_apply, ModularForm.SL_slash, coe_GL_eq_mapGL] using!
    weighted_slash hL hk hP eta φ hinj his w hw A.property

end Finite

section Overlattice

variable {M : Submodule ℤ E}

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem le_dual (hM : IsEven M) (h : L ≤ M) : M ≤ dual L :=
  fun _ hx => mem_dual.mpr fun y hy =>
    mem_dual.mp (isIntegral_iff_le_dual.mp hM.isIntegral hx) y (h hy)

/-- The concrete isotropic subgroup M/L in the discriminant group of L. -/
def overClass (hM : IsEven M) (h : L ≤ M) :
    (M ⧸ L.submoduleOf M) →+ DiscriminantGroup L :=
  ((L.submoduleOf M).mapQ (L.submoduleOf (dual L))
    (Submodule.inclusion (le_dual hM h)) (fun _ hx => hx)).toAddMonoidHom

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem overClass_mk (hM : IsEven M) (h : L ≤ M) (x : M) :
    overClass hM h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.inclusion (le_dual hM h) x) := rfl

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem overClass_injective (hM : IsEven M) (h : L ≤ M) :
    Function.Injective (overClass hM h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [overClass_mk, discriminantGroup_mk_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact fun hx => hx

theorem overClass_isotropic (hM : IsEven M) (h : L ≤ M) (y : M ⧸ L.submoduleOf M) :
    (hM.mono h).discriminantQuadraticChar (overClass hM h y) = 1 := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨m, hm⟩ := isEven_iff.mp hM x x.2
    rw [overClass_mk, IsEven.discriminantQuadraticChar_mk,
      Submodule.coe_inclusion, hm, Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    push_cast
    ring

theorem finite_overClass (hM : IsEven M) (h : L ≤ M) : Finite (M ⧸ L.submoduleOf M) := by
  have := (hM.mono h).isIntegral.finite_discriminantGroup
  exact Finite.of_injective _ (overClass_injective hM h)

/-- A weight on M is periodic modulo L if it agrees at any two vectors
differing by a vector of L. -/
def Periodic (L : Submodule ℤ E) (w : M → ℂ) :=
  ∀ x y : M, (x : E) - y ∈ L → w x = w y

def quotientWeight (L : Submodule ℤ E) (w : M → ℂ) (y : M ⧸ L.submoduleOf M) : ℂ :=
  w (Quotient.out y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem quotientWeight_mk {w : M → ℂ} (hw : Periodic L w) (x : M) :
    quotientWeight L w (Submodule.Quotient.mk x) = w x :=
  hw _ _ ((Submodule.Quotient.eq (L.submoduleOf M)).mp (Submodule.Quotient.mk_out _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem quotientWeight_scalar (eta : DirichletCharacter ℂ P)
    {w : M → ℂ} (hw : Periodic L w)
    (hs : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x)
    (d : ℤ) (hd : IsCoprime d P) (y : M ⧸ L.submoduleOf M) :
    quotientWeight L w (d • y) = eta d * quotientWeight L w y := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, quotientWeight_mk hw, quotientWeight_mk hw, hs d hd]

/-- The sum over all vectors of M, with Q(x) = ‖x‖²/2. -/
def series (w : M → ℂ) (z : ℍ) : ℂ :=
  ∑' x : M, w x * Complex.exp (Real.pi * Complex.I * (‖(x : E)‖ ^ 2 : ℝ) * z)

theorem summable_series (hM : IsEven M) (h : L ≤ M) {w : M → ℂ} (hw : Periodic L w)
    (z : ℍ) :
    Summable fun x : M => w x * Complex.exp (Real.pi * Complex.I * (‖(x : E)‖ ^ 2 : ℝ) * z) := by
  have := hM.discreteTopology
  have := finite_overClass hM h
  obtain ⟨B, hB⟩ := Finite.exists_le fun y => ‖quotientWeight L w y‖
  apply ((summable_thetaSeries M z).norm.mul_left B).of_norm_bounded
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [quotientWeight_mk hw] using hB (Submodule.Quotient.mk x)) (norm_nonneg _)

theorem series_eq_weighted (hM : IsEven M) (h : L ≤ M) {w : M → ℂ} (hw : Periodic L w)
    [Fintype (M ⧸ L.submoduleOf M)] :
    series w = weighted (overClass hM h) (quotientWeight L w) := by
  ext z
  have hf := (summable_series hM h hw z).hasSum.tsum_fiberwise
    (Submodule.Quotient.mk : M → M ⧸ L.submoduleOf M)
  rw [series, ← hf.tsum_eq, tsum_fintype, weighted, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : overClass hM h y =
      Submodule.Quotient.mk (Submodule.inclusion (le_dual hM h) (Quotient.out y)) := by
    rw [← overClass_mk, Submodule.Quotient.mk_out]
  rw [Pi.smul_apply, smul_eq_mul, hy, thetaCosetClass_mk, Submodule.coe_inclusion,
    ← tsum_thetaTerm_fiber M h, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hxy : (Submodule.Quotient.mk (x : M) : M ⧸ L.submoduleOf M) = y := x.2
  have hweight := quotientWeight_mk hw (x : M)
  rw [hxy] at hweight
  rw [hweight]

/-- The periodic weighted theta series is a modular form of weight k
on Γ₀(P) with the product character. There are no analytic hypotheses. -/
theorem periodic_modular (hM : IsEven M) (h : L ≤ M)
    (hk : finrank ℝ E = 2 * k) (hP : level L ∣ P)
    (eta : DirichletCharacter ℂ P) {w : M → ℂ} (hw : Periodic L w)
    (hs : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x) :
    ∃ f : ModularForm ((Gamma1 P).map (mapGL ℝ)) k,
      ⇑f = series w ∧ f ∈ TauCeti.modFormCharSpace k
        (MulChar.equivToUnitHom (character (hM.mono h) hk hP eta)) := by
  let := finite_overClass hM h
  let := Fintype.ofFinite (M ⧸ L.submoduleOf M)
  refine ⟨_, ?_, weightedForm_mem (hM.mono h) hk hP eta (overClass hM h)
    (overClass_injective hM h) (overClass_isotropic hM h)
    (quotientWeight L w) (quotientWeight_scalar eta hw hs)⟩
  exact (series_eq_weighted hM h hw).symm

end Overlattice

/-- The unary factor ϑ(mz) with integral q exponents. -/
def unary (m : ℕ) (z : ℍ) : ℂ :=
  ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) ^ 2 * z)

theorem summable_unary {m : ℕ} (hm : 0 < m) (z : ℍ) :
    Summable fun n : ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) ^ 2 * z) := by
  let u : ℍ := (⟨2 * (m : ℝ), by positivity⟩ : {r : ℝ // 0 < r}) • z
  let e := (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ 1 one_ne_zero).toEquiv
  have h := (summable_thetaSeries (Submodule.span ℤ {1} : Submodule ℤ ℝ) u).comp_injective e.injective
  refine h.congr fun n => ?_
  simp [e, u, Complex.real_smul, Real.norm_eq_abs, sq_abs]
  ring_nf

end

#print axioms class_slash_pos
#print axioms class_slash
#print axioms character_apply
#print axioms diagonal_inverse
#print axioms weighted_slash
#print axioms weightedForm_mem
#print axioms overClass_injective
#print axioms overClass_isotropic
#print axioms summable_series
#print axioms series_eq_weighted
#print axioms periodic_modular
#print axioms summable_unary

end PrimeTwists.LatticeTheta
