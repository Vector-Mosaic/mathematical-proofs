module

public import PrimeTwists.LatticeTheta
public import PrimeTwists.Transformation
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
public import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

@[expose] public section

/-!
# A common weight-two character for the ternary family in §5

Let Tᵢ be full even ternary lattices in possibly different inner product
spaces. Each weight on Tᵢ is periodic modulo l Tᵢ. We use m for the
paper's AM. Extending the weight trivially in the new coordinate gives
the product with ϑ(mz) as an actual rank-four lattice sum.

The theorem `supported_modular` constructs the common character ξ and
the weight-two form for an arbitrary finite linear combination. We use
the positive level 4 l⁸ m ∏ᵢ det Gᵢ. Its prime support is that of m under
the explicit support assumptions in the statement. We identify each
Gram determinant by `gram_eq_det`, compute the discriminant and level
bound of the period lattice, and apply the Jacobi square-class lemmas
in `PrimeTwists.Transformation` to identify every ξ(d) on units.

The hypotheses remaining for the application include the even ternary
lattices, common rational square class, prime supports, periodicity and
scalar transformation of the weights. The analytic product identity,
modularity and character comparison are conclusions of the proofs.
-/

open Module Matrix.SpecialLinearGroup UpperHalfPlane ZLattice CongruenceSubgroup
open scoped MatrixGroups ModularForm Real UpperHalfPlane Pointwise

namespace PrimeTwists.LatticeTheta

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M]
  {l m P : ℕ}

/-- The unary lattice has Gram matrix [2m]. -/
def line (m : ℕ) : Submodule ℤ ℝ :=
  Real.sqrt (↑(2 * m) : ℝ) • (Submodule.span ℤ {1} : Submodule ℤ ℝ)

theorem line_span (m : ℕ) :
    line m = Submodule.span ℤ {Real.sqrt (↑(2 * m) : ℝ)} := by
  simp [line, Submodule.smul_span]

theorem line_even (m : ℕ) : IsEven (line m) := by
  rw [line_span, isEven_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨m * a ^ 2, ?_⟩
  rw [Real.norm_eq_abs, sq_abs, zsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

instance (m : ℕ) : DiscreteTopology (line m) := (line_even m).discreteTopology

instance (m : ℕ) [NeZero m] : IsZLattice ℝ (line m) := by
  constructor
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  let r := Real.sqrt (↑(2 * m) : ℝ)
  have hr : r ≠ 0 := by unfold r; positivity
  have hr' : r ∈ line m := by rw [line_span]; exact Submodule.subset_span (Set.mem_singleton _)
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx := (Submodule.span ℝ (line m : Set ℝ)).smul_mem (x / r) (Submodule.subset_span hr')
  rwa [smul_eq_mul, div_mul_cancel₀ _ hr] at hx

theorem line_card (m : ℕ) : Nat.card (DiscriminantGroup (line m)) = 2 * m := by
  rw [line, isUnimodular_span_one.isIntegral.card_discriminantGroup_sqrt_smul,
    isUnimodular_span_one.card_discriminantGroup_eq_one, Module.finrank_self, pow_one, mul_one]

theorem thetaSeries_line (hm : 0 < m) : thetaSeries (line m) = unary m := by
  ext z
  rw [line_span, thetaSeries_apply, unary]
  let r := Real.sqrt (↑(2 * m) : ℝ)
  have hr : r ≠ 0 := by unfold r; positivity
  rw [← (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ r hr).toEquiv.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [Real.norm_eq_abs, sq_abs, r, mul_pow, Real.sq_sqrt]
  ring_nf

/-- Extend the ternary weight to the orthogonal direct sum by ignoring
the unary component. -/
def liftWeight (m : ℕ) (w : M → ℂ) (x : orthSum M (line m)) : ℂ :=
  w (orthSumEquivProd M (line m) x).1

omit [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem periodic_liftWeight {w : M → ℂ} (hw : Periodic ((l : ℝ) • M) w) (m : ℕ) :
    Periodic ((l : ℝ) • orthSum M (line m)) (liftWeight m w) := by
  intro x y hxy
  obtain ⟨v, hv, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxy
  apply hw
  rw [coe_orthSumEquivProd_apply_fst, coe_orthSumEquivProd_apply_fst]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨v.fst, (mem_orthSum.mp hv).1, by
      simpa only [WithLp.smul_fst, WithLp.sub_fst] using congrArg WithLp.fst he⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem scalar_liftWeight (eta : DirichletCharacter ℂ P) {w : M → ℂ}
    (hs : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x) (m : ℕ)
    (d : ℤ) (hd : IsCoprime d P) (x : orthSum M (line m)) :
    liftWeight m w (d • x) = eta d * liftWeight m w x := by
  rw [liftWeight, liftWeight, map_zsmul, Prod.smul_fst, hs d hd]

/-- The analytic product is precisely the weighted rank-four series. -/
theorem series_liftWeight [NeZero l] (hM : IsEven M) (hm : 0 < m)
    {w : M → ℂ} (hw : Periodic ((l : ℝ) • M) w) :
    series (liftWeight m w) = series w * unary m := by
  ext z
  rw [Pi.mul_apply, ← thetaSeries_line hm, series, series, thetaSeries_apply,
    tsum_mul_tsum_of_summable_norm (summable_series hM (natCast_smul_le M l) hw z).norm
      (summable_thetaSeries (line m) z).norm,
    ← (orthSumEquivProd M (line m)).symm.toEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [LinearEquiv.coe_toEquiv, liftWeight, LinearEquiv.apply_symm_apply,
    coe_orthSumEquivProd_symm_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Positive Gram determinant of the ternary lattice. -/
def gram (M : Submodule ℤ E) : ℕ := Nat.card (DiscriminantGroup M)

omit [FiniteDimensional ℝ E] in
theorem gram_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hM : IsEven M) (b : Basis ι ℤ M) :
    (gram M : ℤ) = (LinearMap.BilinForm.toMatrix b hM.isIntegral.integralForm).det :=
  (hM.isIntegral.det_toMatrix_integralForm b).symm

theorem gram_pos (hM : IsEven M) : 0 < gram M := by
  have := hM.isIntegral.finite_discriminantGroup
  exact Nat.card_pos

theorem rank_four (h3 : finrank ℝ E = 3) : finrank ℝ (WithLp 2 (E × ℝ)) = 2 * 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, h3, Module.finrank_self]

/-- The period lattice Λ = l (M ⊕ √(2m) ℤ). -/
abbrev periodLattice (M : Submodule ℤ E) (l m : ℕ) :=
  (l : ℝ) • orthSum M (line m)

omit [FiniteDimensional ℝ E] [DiscreteTopology M] [IsZLattice ℝ M] in
theorem period_even (hM : IsEven M) (l m : ℕ) : IsEven (periodLattice M l m) :=
  (isEven_orthSum_iff.mpr ⟨hM, line_even m⟩).mono (natCast_smul_le _ l)

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem period_card (hM : IsEven M) (h3 : finrank ℝ E = 3) (l m : ℕ) :
    Nat.card (DiscriminantGroup (periodLattice M l m)) = l ^ 8 * (2 * m * gram M) := by
  have h := (isEven_orthSum_iff.mpr ⟨hM, line_even m⟩).isIntegral.card_discriminantGroup_sqrt_smul
    (m := l ^ 2)
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity), rank_four h3,
    card_discriminantGroup_orthSum, line_card] at h
  rw [periodLattice, h, gram]
  ring

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem period_discr (hM : IsEven M) (h3 : finrank ℝ E = 3) (l m : ℕ) :
    signedDiscr (periodLattice M l m) = (l : ℤ) ^ 8 * (2 * m * (gram M : ℤ)) := by
  rw [signedDiscr_def, rank_four h3, period_card hM h3]
  push_cast
  ring

omit [DiscreteTopology M] [IsZLattice ℝ M] in
theorem period_level_dvd (hM : IsEven M) (h3 : finrank ℝ E = 3) (l m : ℕ) :
    level (periodLattice M l m) ∣ 2 * (l ^ 8 * (2 * m * gram M)) := by
  rw [← period_card hM h3]
  exact level_dvd_two_mul_card_discriminantGroup

theorem gram_dvd_level_pow [NeZero l] [NeZero m] (hM : IsEven M) (h3 : finrank ℝ E = 3)
    (hP : level (periodLattice M l m) ∣ P) : gram M ∣ P ^ 4 := by
  have h := card_discriminantGroup_dvd_level_pow (L := periodLattice M l m)
  rw [period_card hM h3, rank_four h3] at h
  apply dvd_trans _ (h.trans (pow_dvd_pow_of_dvd hP 4))
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

section Product

variable [NeZero l] [NeZero m]

/-- At every P-unit d the lattice character can be evaluated using a
representative g of the rational square class of the ternary determinant. -/
theorem period_character_value (hM : IsEven M) (h3 : finrank ℝ E = 3)
    (hP : level (periodLattice M l m) ∣ P) (hl : l ∣ P) (h2 : Even P)
    (eta : DirichletCharacter ℂ P) {g : ℕ} (hg : 0 < g) (hgP : g ∣ P ^ 4)
    (hsq : IsSquare ((gram M : ℚ) / g)) {d : ℤ} (hd : IsCoprime d P) :
    character (period_even hM l m) (k := 2) (rank_four h3) hP eta d =
      eta d * (TauCeti.kroneckerSym (2 * m * (g : ℤ)) d : ℂ) := by
  have hGP := gram_dvd_level_pow hM h3 hP
  rw [character_apply _ _ _ _ hd, period_discr hM h3]
  obtain ⟨a, b, hab⟩ := hd
  have hdet : a * d - (-b) * P = 1 := by rwa [neg_mul, sub_neg_eq_add]
  have ho := Transformation.odd_denominator hdet ((Int.even_natCast P).mpr h2)
  have hs : IsSquare ((gram M : ℤ) * g) := by
    apply Transformation.square_product (by positivity)
    simpa only [Int.cast_natCast] using hsq
  have hG : (gram M : ℤ) ∣ (P : ℤ) ^ 4 := by exact_mod_cast hGP
  have hgp : (g : ℤ) ∣ (P : ℤ) ^ 4 := by exact_mod_cast hgP
  rw [TauCeti.kroneckerSym_of_odd _ ho, TauCeti.kroneckerSym_of_odd _ ho,
    ite_eq_right (by rintro ⟨hh, -⟩; exact (by positivity : (0 : ℤ) ≤
      (l : ℤ) ^ 8 * (2 * m * (gram M : ℤ))).not_gt hh),
    ite_eq_right (by rintro ⟨hh, -⟩; exact (by positivity : (0 : ℤ) ≤ 2 * m * (g : ℤ)).not_gt hh),
    Transformation.jacobi_invariant hdet (2 * m) (Int.natCast_dvd_natCast.mpr hl)
      ⟨4, hG⟩ ⟨4, hgp⟩ hs]

/-- Modularity of a single ternary series times ϑ(mz). -/
theorem series_mul_unary_modular (hM : IsEven M) (h3 : finrank ℝ E = 3)
    (hP : level (periodLattice M l m) ∣ P) (eta : DirichletCharacter ℂ P)
    {w : M → ℂ} (hw : Periodic ((l : ℝ) • M) w)
    (hs : ∀ d : ℤ, IsCoprime d P → ∀ x, w (d • x) = eta d * w x) :
    ∃ W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2,
      ⇑W = series w * unary m ∧ W ∈ TauCeti.modFormCharSpace 2 (MulChar.equivToUnitHom
        (character (period_even hM l m) (k := 2) (rank_four h3) hP eta)) := by
  have hu := isEven_orthSum_iff.mpr ⟨hM, line_even m⟩
  obtain ⟨f, hf, hmem⟩ := periodic_modular hu (natCast_smul_le _ l) (k := 2)
    (rank_four h3) hP eta (periodic_liftWeight hw m) (scalar_liftWeight eta hs m)
  exact ⟨f, hf.trans (series_liftWeight hM (NeZero.pos m) hw), hmem⟩

end Product

/-- Equality of nebentypus characters follows from agreement on the
integer representatives coprime to the modulus. -/
theorem character_ext {χ ξ : DirichletCharacter ℂ P}
    (h : ∀ d : ℤ, IsCoprime d P → χ d = ξ d) : χ = ξ := by
  apply MulChar.ext
  intro x
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective (x : ZMod P)
  have hu : IsUnit (d : ZMod P) := hd.symm ▸ x.isUnit
  rw [← hd]
  exact h d ((ZMod.isUnit_intCast_iff_isCoprime _ _).mp hu).symm

section Family

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)] {T : ∀ i, Submodule ℤ (V i)}
  [∀ i, DiscreteTopology (T i)] [∀ i, IsZLattice ℝ (T i)]

/-- The weighted family has one Dirichlet character. The identity of
functions is expressed before distributing the common unary factor. -/
theorem sum_series_mul_unary_modular [NeZero l] [NeZero m]
    (hT : ∀ i, IsEven (T i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
    (hP : ∀ i, level (periodLattice (T i) l m) ∣ P) (hl : l ∣ P) (h2 : Even P)
    (i₀ : ι) (hsq : ∀ i, IsSquare ((gram (T i) : ℚ) / gram (T i₀)))
    (eta : DirichletCharacter ℂ P) (w : ∀ i, T i → ℂ) (a : ι → ℂ)
    (hw : ∀ i, Periodic ((l : ℝ) • T i) (w i))
    (hs : ∀ i (d : ℤ), IsCoprime d P → ∀ x, w i (d • x) = eta d * w i x) :
    ∃ (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2) (ξ : DirichletCharacter ℂ P),
      ⇑W = (∑ i, a i • series (w i)) * unary m ∧
      W ∈ TauCeti.modFormCharSpace 2 (MulChar.equivToUnitHom ξ) ∧
      ∀ d : ℤ, IsCoprime d P →
        ξ d = eta d * (TauCeti.kroneckerSym (2 * m * (gram (T i₀) : ℤ)) d : ℂ) := by
  let χ (i : ι) := character (period_even (hT i) l m) (k := 2) (rank_four (h3 i)) (hP i) eta
  have hval (i : ι) (d : ℤ) (hd : IsCoprime d P) :
      χ i d = eta d * (TauCeti.kroneckerSym (2 * m * (gram (T i₀) : ℤ)) d : ℂ) :=
    period_character_value (hT i) (h3 i) (hP i) hl h2 eta (gram_pos (hT i₀))
      (gram_dvd_level_pow (hT i₀) (h3 i₀) (hP i₀)) (hsq i) hd
  have heq (i : ι) : χ i = χ i₀ :=
    character_ext fun d hd => (hval i d hd).trans (hval i₀ d hd).symm
  choose f hf hmem using fun i =>
    series_mul_unary_modular (hT i) (h3 i) (hP i) eta (hw i) (hs i)
  refine ⟨∑ i, a i • f i, χ i₀, ?_, ?_, hval i₀⟩
  · rw [FunLike.coe_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [FunLike.coe_smul, hf i, smul_mul_assoc]
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← heq i]
    exact hmem i

/-- A simultaneous level for all summands. Here m = AM in §5.
It need not be the least level. -/
def familyLevel (T : ∀ i, Submodule ℤ (V i)) (l m : ℕ) : ℕ :=
  2 * (l ^ 8 * (2 * m * ∏ i, gram (T i)))

theorem familyLevel_pos (hT : ∀ i, IsEven (T i)) (hl : 0 < l) (hm : 0 < m) :
    0 < familyLevel T l m := by
  have hprod : 0 < ∏ i, gram (T i) := Finset.prod_pos fun i _ => gram_pos (hT i)
  unfold familyLevel
  positivity

omit [∀ i, FiniteDimensional ℝ (V i)] [∀ i, DiscreteTopology (T i)]
  [∀ i, IsZLattice ℝ (T i)] in
theorem familyLevel_dvd (T : ∀ i, Submodule ℤ (V i)) (l m : ℕ) :
    l ∣ familyLevel T l m ∧ m ∣ familyLevel T l m ∧ Even (familyLevel T l m) := by
  unfold familyLevel
  refine ⟨dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self l (by decide : 8 ≠ 0)) _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _,
    even_two_mul _⟩

omit [∀ i, DiscreteTopology (T i)] [∀ i, IsZLattice ℝ (T i)] in
theorem level_dvd_familyLevel (hT : ∀ i, IsEven (T i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
    (l m : ℕ) (i : ι) : level (periodLattice (T i) l m) ∣ familyLevel T l m :=
  (period_level_dvd (hT i) (h3 i) l m).trans <| Nat.mul_dvd_mul_left _ <|
    Nat.mul_dvd_mul_left _ <| Nat.mul_dvd_mul_left _ <|
      Finset.dvd_prod_of_mem (fun j => gram (T j)) (Finset.mem_univ i)

omit [∀ i, FiniteDimensional ℝ (V i)] [∀ i, DiscreteTopology (T i)]
  [∀ i, IsZLattice ℝ (T i)] in
/-- If all the auxiliary factors are supported on primes dividing m,
the level has exactly the same prime divisors as m. -/
theorem familyLevel_support (h2 : 2 ∣ m)
    (hl : ∀ p : ℕ, p.Prime → p ∣ l → p ∣ m)
    (hG : ∀ i (p : ℕ), p.Prime → p ∣ gram (T i) → p ∣ m)
    (p : ℕ) (hp : p.Prime) : p ∣ familyLevel T l m ↔ p ∣ m := by
  refine ⟨?_, fun h => h.trans (familyLevel_dvd T l m).2.1⟩
  intro h
  rw [familyLevel, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at h
  rcases h with h | h | (h | h) | h
  · exact h.trans h2
  · exact hl p hp (hp.dvd_of_dvd_pow h)
  · exact h.trans h2
  · exact h
  · obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact hG i p hp hi

/-- The weight-two statement of §5 at an explicit positive level supported
on the prescribed primes. The scalar character need only be given modulo l. -/
theorem supported_modular [NeZero l] [NeZero m]
    (hT : ∀ i, IsEven (T i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
    (h2 : 2 ∣ m) (hl : ∀ p : ℕ, p.Prime → p ∣ l → p ∣ m)
    (hG : ∀ i (p : ℕ), p.Prime → p ∣ gram (T i) → p ∣ m)
    (i₀ : ι) (hsq : ∀ i, IsSquare ((gram (T i) : ℚ) / gram (T i₀)))
    (eta : DirichletCharacter ℂ l) (w : ∀ i, T i → ℂ) (a : ι → ℂ)
    (hw : ∀ i, Periodic ((l : ℝ) • T i) (w i))
    (hs : ∀ i (d : ℤ), IsCoprime d m → ∀ x, w i (d • x) = eta d * w i x) :
    let P := familyLevel T l m
    0 < P ∧ (∀ p : ℕ, p.Prime → (p ∣ P ↔ p ∣ m)) ∧
    ∃ (W : ModularForm ((Gamma1 P).map (mapGL ℝ)) 2) (ξ : DirichletCharacter ℂ P),
      ⇑W = (∑ i, a i • series (w i)) * unary m ∧
      W ∈ TauCeti.modFormCharSpace 2 (MulChar.equivToUnitHom ξ) ∧
      ∀ d : ℤ, IsCoprime d P →
        ξ d = eta d * (TauCeti.kroneckerSym (2 * m * (gram (T i₀) : ℤ)) d : ℂ) := by
  obtain ⟨hlP, hmP, he⟩ := familyLevel_dvd T l m
  refine ⟨familyLevel_pos hT (NeZero.pos l) (NeZero.pos m), familyLevel_support h2 hl hG, ?_⟩
  have hscalar (i : ι) (d : ℤ) (hd : IsCoprime d (familyLevel T l m)) (x : T i) :
      w i (d • x) = DirichletCharacter.changeLevel hlP eta d * w i x := by
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd]
    exact hs i d (hd.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hmP)) x
  obtain ⟨W, ξ, hW, hmem, hval⟩ := sum_series_mul_unary_modular hT h3
    (level_dvd_familyLevel hT h3 l m) hlP he i₀ hsq
    (DirichletCharacter.changeLevel hlP eta) w a hw hscalar
  refine ⟨W, ξ, hW, hmem, fun d hd => ?_⟩
  rw [hval d hd, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hd]

end Family

end

#print axioms thetaSeries_line
#print axioms periodic_liftWeight
#print axioms series_liftWeight
#print axioms gram_eq_det
#print axioms period_card
#print axioms period_discr
#print axioms period_level_dvd
#print axioms period_character_value
#print axioms series_mul_unary_modular
#print axioms sum_series_mul_unary_modular
#print axioms familyLevel_support
#print axioms supported_modular

end PrimeTwists.LatticeTheta
