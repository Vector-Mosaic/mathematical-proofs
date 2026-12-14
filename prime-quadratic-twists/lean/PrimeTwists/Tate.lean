module

public import PrimeTwists.Kummer
public import PrimeTwists.Frobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
public import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter

@[expose] public section

/-!
# The two-adic geometric division tower

For an elliptic curve over the rationals, express the action on its actual
Tate module in coordinates. Reducing those coordinates modulo each power
of two yields the torsion bases in the Kummer detector. A rational point
admits a compatible system of divisions, since multiplication by two is
surjective on geometric points.
-/

noncomputable section

namespace PrimeTwists.Tate

open scoped Classical WeierstrassCurve Topology ComplexConjugate
open Matrix Filter WeierstrassCurve.Affine Kummer TauCeti

abbrev K := AlgebraicClosure ℚ
abbrev Points (E : WeierstrassCurve ℚ) := (E⁄K).toAffine.Point

/-- Complex conjugation through an arbitrary complex embedding. -/
def conjugation (ι : K →+* ℂ) : GQ :=
  let : Algebra K ℂ := ι.toAlgebra
  (Complex.conjAe.restrictScalars ℚ).restrictNormal K

theorem conjugation_apply (ι : K →+* ℂ) (x : K) :
    ι (conjugation ι x) = conj (ι x) := by
  let : Algebra K ℂ := ι.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) K x

theorem conjugation_squared (ι : K →+* ℂ) :
    conjugation ι * conjugation ι = 1 := by
  apply AlgEquiv.ext
  intro x
  apply ι.injective
  change ι (conjugation ι (conjugation ι x)) = ι x
  rw [conjugation_apply, conjugation_apply, starRingEnd_self_apply]

/-- One embedding is always available, without an additional hypothesis. -/
def embedding : K →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom

theorem conjugation_root (ι : K →+* ℂ) (n : ℕ) (t : K) (ht : t ^ 2 ^ n = 1) :
    conjugation ι t * t = 1 := by
  apply ι.injective
  have hpow : ι t ^ 2 ^ n = 1 := by rw [← map_pow, ht, map_one]
  rw [map_mul, conjugation_apply, map_one,
    ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow (by positivity))]
  exact inv_mul_cancel₀ (by
    intro h
    rw [h, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow)

variable (E : WeierstrassCurve ℚ)

/-- Geometric point action under a field automorphism. -/
def act (σ : GQ) : Points E ≃+ Points E :=
  (Point.map (W' := E) σ.toAlgHom).toAddEquiv (Point.map (σ⁻¹).toAlgHom)
    (by
      ext x
      change Point.map (σ⁻¹).toAlgHom (Point.map σ.toAlgHom x) = x
      rw [Point.map_map]
      change Point.map (σ⁻¹ * σ).toAlgHom x = x
      rw [inv_mul_cancel]
      exact Point.map_id x)
    (by
      ext x
      change Point.map σ.toAlgHom (Point.map (σ⁻¹).toAlgHom x) = x
      rw [Point.map_map]
      change Point.map (σ * σ⁻¹).toAlgHom x = x
      rw [mul_inv_cancel]
      exact Point.map_id x)

theorem act_mul (σ τ : GQ) (x : Points E) :
    act E (σ * τ) x = act E σ (act E τ x) :=
  (Point.map_map τ.toAlgHom σ.toAlgHom x).symm

/-- All geometric points have open stabilizer since both coordinates
are algebraic over the rationals. -/
theorem act_locallyConstant (x : Points E) : IsLocallyConstant fun σ : GQ => act E σ x := by
  rcases x with _ | ⟨a, b, h⟩
  · exact IsLocallyConstant.const 0
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ => ?_
  filter_upwards
    [(IsLocallyConstant.iff_eventually_eq _).1
        ((Algebra.IsIntegral.isIntegral (R := ℚ) a).isLocallyConstant_apply) σ₀,
      (IsLocallyConstant.iff_eventually_eq _).1
        ((Algebra.IsIntegral.isIntegral (R := ℚ) b).isLocallyConstant_apply) σ₀]
    with σ ha hb
  change Point.map σ.toAlgHom (Point.some _ _ h) = Point.map σ₀.toAlgHom (Point.some _ _ h)
  simp only [Point.map_some, Point.some.injEq]
  exact ⟨ha, hb⟩

/-- Extension of scalars from the rational points. -/
def rational : E.toAffine.Point →+ Points E := Point.baseChange ℚ K (W' := E)

theorem rational_injective : Function.Injective (rational E) :=
  Point.map_injective (W' := E) (Algebra.ofId ℚ K)

theorem act_rational (σ : GQ) (R : E.toAffine.Point) :
    act E σ (rational E R) = rational E R :=
  Point.map_baseChange (W' := E) σ.toAlgHom R

variable [E.IsElliptic]

theorem divisions (R : E.toAffine.Point) :
    ∃ P : ℕ → Points E, (∀ j, (2 ^ j : ℕ) • P j = rational E R) ∧
      ∀ j, (2 : ℕ) • P (j + 1) = P j :=
  compatible_points (rational E R) ((E⁄K).toAffine.nsmul_surjective (by norm_num))

/-- A fixed choice of basis used at every level. -/
def basis : Module.Basis (Fin 2) ℤ_[2] (TateModule 2 (Points E)) :=
  (Pi.basisFun ℤ_[2] (Fin 2)).map
    ((E⁄K).nonempty_linearEquiv_tateModule (ℓ := 2) (by norm_num)).some.symm

/-- Matrix representation attached to the actual two-adic Tate module. -/
def ρ : GQ →* Mat :=
  (LinearMap.toMatrixAlgEquiv (basis E)).toMonoidHom.comp
    (E.tateModuleGaloisRepresentation 2)

theorem ρ_apply (σ : GQ) :
    ρ E σ = LinearMap.toMatrix (basis E) (basis E)
      (E.tateModuleGaloisRepresentation 2 σ) := rfl

theorem det_ρ (σ : GQ) :
    (ρ E σ).det = ((cyclotomicCharacter K 2 σ.toRingEquiv : ℤ_[2]ˣ) : ℤ_[2]) := by
  rw [ρ_apply, LinearMap.det_toMatrix]
  exact det_tateModuleGaloisRepresentation (W := E) (ℓ := 2) (by norm_num) σ

theorem repr_ρ (σ : GQ) (x : TateModule 2 (Points E)) :
    ρ E σ *ᵥ (basis E).equivFun x =
      (basis E).equivFun (E.tateModuleGaloisRepresentation 2 σ x) := by
  rw [ρ_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]

/-- The coordinates modulo a power of two give the corresponding
linear combination of the projected basis vectors. -/
def atLevel (j : ℕ) : V j →+ TateModuleLevel 2 (Points E) j where
  toFun v := ∑ i, v i • TateModule.proj j (basis E i)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem atLevel_red (j : ℕ) (x : TateModule 2 (Points E)) :
    atLevel E j (red j ((basis E).equivFun x)) = TateModule.proj j x := by
  conv_rhs => rw [← (basis E).sum_repr x, map_sum]
  simp only [TateModule.proj_smul]
  rfl

theorem atLevel_bijective (j : ℕ) : Function.Bijective (atLevel E j) := by
  have hcard (n : ℕ) : Nat.card (TateModuleLevel 2 (Points E) n) = (2 ^ n) ^ 2 :=
    (E⁄K).natCard_tateModuleLevel (ℓ := 2) (by norm_num) n
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (by decide) hcard) j y
    exact ⟨_, atLevel_red E j x⟩
  · rw [hcard]
    change Nat.card (Fin 2 → ZMod (2 ^ j)) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Inclusion of the full level subgroup into the geometric points. -/
def tors (j : ℕ) : V j →+ Points E :=
  (AddSubgroup.torsionBy (Points E) ((2 ^ j : ℕ) : ℤ)).subtype.comp (atLevel E j)

theorem tors_red (j : ℕ) (x : TateModule 2 (Points E)) :
    tors E j (red j ((basis E).equivFun x)) = (TateModule.proj j x : Points E) :=
  congrArg Subtype.val (atLevel_red E j x)

theorem tors_faithful (j : ℕ) : Function.Injective (tors E j) :=
  Subtype.val_injective.comp (atLevel_bijective E j).1

theorem tors_kernel (j : ℕ) (x : Points E) :
    (2 ^ j : ℕ) • x = 0 ↔ ∃ v, tors E j v = x := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (atLevel_bijective E j).2 ⟨x, AddSubgroup.torsionBy.nsmul_iff.2 h⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, rfl⟩
    exact AddSubgroup.torsionBy.nsmul_iff.mp (atLevel E j v).2

theorem tors_compatible (j : ℕ) (v : T) :
    2 • tors E (j + 1) (red (j + 1) v) = tors E j (red j v) := by
  obtain ⟨x, rfl⟩ := (basis E).equivFun.surjective v
  rw [tors_red, tors_red]
  simpa only [tateModuleTransition_apply] using congrArg Subtype.val (TateModule.proj_succ x j)

theorem tors_equivariant (j : ℕ) (σ : GQ) (v : V j) :
    act E σ (tors E j v) = tors E j (redMat j (ρ E σ) *ᵥ v) := by
  obtain ⟨y, rfl⟩ := surjective_red j v
  obtain ⟨x, rfl⟩ := (basis E).equivFun.surjective y
  rw [← red_mulVec, repr_ρ, tors_red, tors_red]
  exact (E.coe_proj_tateModuleGaloisRepresentation σ x j).symm

variable (R : E.toAffine.Point)

/-- The geometric division tower for a rational point. The basis and
representation depend only on the curve. -/
def tower : DivisionTower GQ (Points E) where
  act := act E
  act_mul := act_mul E
  ρ := ρ E
  tors := tors E
  faithful := tors_faithful E
  kernel := tors_kernel E
  compatible := tors_compatible E
  equivariant := tors_equivariant E
  R := rational E R
  rational σ := act_rational E σ R
  point := (divisions E R).choose
  division := (divisions E R).choose_spec.1
  coherent := (divisions E R).choose_spec.2

theorem locallyConstant : (tower E R).LocallyConstant :=
  fun σ x => (IsLocallyConstant.iff_eventually_eq _).1 (act_locallyConstant E x) σ

theorem tower_ρ : (tower E R).ρ = ρ E := rfl

theorem tower_R : (tower E R).R = rational E R := rfl

theorem tower_act (σ : GQ) (x : Points E) :
    (tower E R).act σ x = Point.map σ.toAlgHom x := rfl

/-- The geometric point retains the full order of the rational point,
including infinite order. -/
theorem tower_R_order : addOrderOf (tower E R).R = addOrderOf R :=
  addOrderOf_injective (rational E) (rational_injective E) R

theorem continuous_ρ : Continuous (ρ E) :=
  (tower E 0).continuous_ρ (locallyConstant E 0)

theorem continuous_z : Continuous (tower E R).action.z :=
  (tower E R).continuous_z (locallyConstant E R)

/-- Conjugation acts by inversion on all two-power roots of unity.
The determinant formula then gives the sign in integral coordinates. -/
theorem determinant (ι : K →+* ℂ) : ((tower E R).ρ (conjugation ι)).det = -1 := by
  rw [tower_ρ, det_ρ, cyclotomicCharacter_eq_neg_one 2
    (g := (conjugation ι).toRingEquiv) (conjugation_root ι)]
  rfl

#print axioms conjugation_squared
#print axioms conjugation_root
#print axioms rational_injective
#print axioms divisions
#print axioms det_ρ
#print axioms atLevel_bijective
#print axioms tors_equivariant
#print axioms tower
#print axioms tower_R_order
#print axioms locallyConstant
#print axioms continuous_ρ
#print axioms continuous_z
#print axioms determinant

end PrimeTwists.Tate
