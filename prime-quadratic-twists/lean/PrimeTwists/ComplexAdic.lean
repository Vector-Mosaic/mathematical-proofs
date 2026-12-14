module

public import PrimeTwists.Filtration
public import TauCeti.NumberTheory.Padics.Complex.Basic

@[expose] public section

/-!
# Two-adic coefficients without a discreteness assumption

The map from the complex numbers is a field isomorphism chosen using
cardinality. No topological compatibility is asserted. All norms, integral
elements, closed sets and divisibility conditions below refer to the target.
The levels count powers of two. A gap only separates strict thresholds in
this filtration, since the value group of the target is not discrete.
-/

noncomputable section
namespace PrimeTwists.ComplexAdic

/-- The coefficient field and its valuation ring. -/
abbrev B := ℂ_[2]
abbrev R := 𝓞_ℂ_[2]

open Cardinal
open scoped Cardinal

/-- The upper bound uses separability and completeness. The lower bound
holds for every complete nontrivially normed field. -/
theorem cardinal : #B = 𝔠 := by
  refine le_antisymm ?_ (continuum_le_cardinal_of_nontriviallyNormedField B)
  obtain ⟨_, _, hsurj⟩ := exists_nat_nat_continuous_surjective_of_completeSpace B
  simpa only [mk_arrow, mk_nat, lift_id, aleph0_power_aleph0] using mk_le_of_surjective hsurj

/-- Abstract field isomorphism, with no continuity assumption. -/
def equiv : ℂ ≃+* B :=
  Classical.choice (IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [mk_complex]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (mk_complex.trans cardinal.symm)))

def embedding : ℂ →+* B := equiv.toRingHom

theorem embedding_injective : Function.Injective embedding := embedding.injective

theorem integral_iff (x : B) : x ∈ R ↔ ‖x‖ ≤ 1 := by
  rw [R, PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
    PadicComplex.valuation_coe, NNReal.coe_one]

theorem norm_two_lt_one : ‖(2 : B)‖ < 1 := by
  simpa only [Nat.cast_ofNat] using PadicComplex.norm_p_lt_one 2

theorem norm_two_pos : 0 < ‖(2 : B)‖ := norm_pos_iff.mpr two_ne_zero

/-- A finite-order scalar maps into the integral coefficient ring. -/
theorem integral_of_pow_eq_one (ι : ℂ →+* B) {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ^ n = 1) :
    ι z ∈ R := by
  rw [integral_iff]
  by_contra! h
  have hgt := one_lt_pow₀ h hn
  rw [← norm_pow, ← map_pow, hz, map_one, norm_one] at hgt
  exact lt_irrefl _ hgt

/-- A primitive root can be lifted with its order preserved. -/
theorem lift_primitive {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    ∃ u : R, (u : B) = embedding z ∧ IsPrimitiveRoot u n := by
  refine ⟨⟨_, integral_of_pow_eq_one embedding hn hz.pow_eq_one⟩, rfl, ?_⟩
  exact IsPrimitiveRoot.coe_submonoidClass_iff.mp (hz.map_of_injective embedding.injective)

instance enoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity R n where
  prim := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
    obtain ⟨u, _, hu⟩ := lift_primitive (NeZero.ne n) hζ
    exact ⟨u, hu⟩
  cyc := rootsOfUnity.isCyclic _ _

/-- Move a character on integral units back to the complex numbers using
the inverse field isomorphism. -/
def complexCharacter {U : Type*} [Monoid U] (ψ : U →* Rˣ) : U →* ℂˣ :=
  (Units.map (equiv.symm.toRingHom.comp R.subtype).toMonoidHom).comp ψ

theorem embedding_complexCharacter {U : Type*} [Monoid U] (ψ : U →* Rˣ) (x : U) :
    embedding (complexCharacter ψ x : ℂ) = ((ψ x : R) : B) :=
  equiv.apply_symm_apply _

/-- A complex character of a finite group yields a character of integral
units under any field embedding. -/
def integralCharacter {U : Type*} [Group U] [Finite U]
    (ι : ℂ →+* B) (χ : U →* ℂˣ) : U →* Rˣ := by
  let f : U →* B := ι.toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
  have hint (u : U) : f u ∈ R := by
    apply integral_of_pow_eq_one ι (Nat.card_pos (α := U)).ne'
    rw [← map_pow, pow_card_eq_one', map_one]
  exact (f.codRestrict R hint).toHomUnits

theorem coe_integralCharacter {U : Type*} [Group U] [Finite U]
    (ι : ℂ →+* B) (χ : U →* ℂˣ) (x : U) :
    ((integralCharacter ι χ x : R) : B) = ι (χ x : ℂ) := rfl

/-- Closed balls in the whole coefficient field, as integral submodules. -/
def filtration : Filtration R B where
  level k :=
    { carrier := {x | ‖x‖ ≤ ‖(2 : B)‖ ^ k}
      zero_mem' := by
        change ‖(0 : B)‖ ≤ _
        rw [norm_zero]
        exact pow_nonneg norm_two_pos.le _
      add_mem' := fun {x y} hx hy =>
        (PadicComplex.isNonarchimedean 2 x y).trans (max_le hx hy)
      smul_mem' := by
        intro r x hx
        change ‖(r : B) * x‖ ≤ _
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((integral_iff _).mp r.property)).trans hx }
  anti := by
    intro a b hab x hx
    exact (show ‖x‖ ≤ ‖(2 : B)‖ ^ b from hx).trans
      (pow_le_pow_of_le_one norm_two_pos.le norm_two_lt_one.le hab)
  twice := by
    intro k x hx
    change ‖(2 : ℕ) • x‖ ≤ ‖(2 : B)‖ ^ (k + 1)
    rw [two_nsmul, ← two_mul, norm_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left hx norm_two_pos.le

theorem mem_level (k : ℕ) (x : B) :
    x ∈ filtration.level k ↔ ‖x‖ ≤ ‖(2 : B)‖ ^ k := Iff.rfl

theorem mem_level_zero (x : B) :
    x ∈ filtration.level 0 ↔ x ∈ R := by
  rw [mem_level, pow_zero, integral_iff]

theorem isClosed_level (k : ℕ) :
    IsClosed (filtration.level k : Set B) :=
  isClosed_le continuous_norm continuous_const

theorem shift_exact (τ k : ℕ) (x : B) :
    (2 ^ τ : ℕ) • x ∈ filtration.level (τ + k) ↔ x ∈ filtration.level k := by
  rw [mem_level, mem_level, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow,
    pow_add, mul_le_mul_iff_right₀ (pow_pos norm_two_pos _)]

theorem shift_iff {τ a : ℕ} (hτ : τ ≤ a) (x : B) :
    (2 ^ τ : ℕ) • x ∈ filtration.level a ↔ x ∈ filtration.level (a - τ) := by
  have h := shift_exact τ (a - τ) x
  rwa [Nat.add_sub_of_le hτ] at h

/-- The congruence level is exactly the lattice of multiples of `2 ^ a`. -/
theorem mem_power_iff (a : ℕ) (x : B) :
    x ∈ filtration.level a ↔ ∃ u : R, x = (2 : B) ^ a * (u : B) := by
  have hs (y : B) := shift_exact a 0 y
  simp only [Nat.add_zero, mem_level_zero, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  constructor
  · intro hx
    have h : (2 : B) ^ a * (x / 2 ^ a) = x := mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)
    exact ⟨⟨_, (hs _).mp (h.symm ▸ hx)⟩, h.symm⟩
  · rintro ⟨u, rfl⟩
    exact (hs _).mpr u.property

/-- The image of `1` has exact order `2 ^ a` modulo `2 ^ a R`. -/
theorem order_one (a : ℕ) :
    addOrderOf ((filtration.level a).mkQ 1) = 2 ^ a := by
  have hpow (m n : ℕ) :
      (2 ^ m : ℕ) • (filtration.level n).mkQ 1 = 0 ↔ n ≤ m := by
    rw [← map_nsmul, Nat.smul_one_eq_cast, Nat.cast_pow, Nat.cast_ofNat,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_level, norm_pow,
      pow_le_pow_iff_right_of_lt_one₀ norm_two_pos norm_two_lt_one]
  cases a with
  | zero =>
    have h := (hpow 0 0).mpr le_rfl
    rw [pow_zero, one_smul] at h
    rw [h, addOrderOf_zero, pow_zero]
  | succ n =>
    exact addOrderOf_eq_prime_pow (mt (hpow n (n + 1)).mp (Nat.not_succ_le_self n))
      ((hpow (n + 1) (n + 1)).mpr le_rfl)

/-- Additive inclusion into the quotient of the field by an integral lattice. -/
def inclusion (a : ℕ) : ZMod (2 ^ a) →+ B ⧸ filtration.level a :=
  ZMod.lift (2 ^ a) ⟨(filtration.level a).mkQ.toAddMonoidHom.comp (Int.castAddHom B), by
    change (filtration.level a).mkQ (((↑(2 ^ a : ℕ)) : ℤ) : B) = 0
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_level, norm_pow]⟩

theorem inclusion_cast (a : ℕ) (m : ℤ) :
    inclusion a (m : ZMod (2 ^ a)) = (filtration.level a).mkQ (m : B) :=
  ZMod.lift_coe _ _ m

theorem lift_val (a : ℕ) (y : ZMod (2 ^ a)) :
    (filtration.level a).mkQ (y.val : B) = inclusion a y := by
  simpa using (inclusion_cast a (y.val : ℤ)).symm

theorem inclusion_injective (a : ℕ) : Function.Injective (inclusion a) := by
  unfold inclusion
  apply (ZMod.lift_injective _).mpr
  intro m hm
  change (filtration.level a).mkQ (m : B) = 0 at hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← order_one a,
    addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul, zsmul_one]
  exact hm

theorem inclusion_order (a : ℕ) (y : ZMod (2 ^ a)) :
    addOrderOf (inclusion a y) = addOrderOf y :=
  addOrderOf_injective _ (inclusion_injective a) y

theorem order_of_lift (a : ℕ) {x : B} {y : ZMod (2 ^ a)}
    (hlift : (filtration.level a).mkQ x = inclusion a y) :
    addOrderOf ((filtration.level a).mkQ x) = addOrderOf y := by
  rw [hlift, inclusion_order]

theorem nsmul_lift_iff (a : ℕ) {x : B} {y : ZMod (2 ^ a)}
    (hlift : (filtration.level a).mkQ x = inclusion a y) (m : ℕ) :
    m • x ∈ filtration.level a ↔ m • y = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, hlift, ← map_nsmul]
  exact (inclusion_injective a).eq_iff' (map_zero _)

/-- Recover the separation inequalities at the relaxed level directly.
No first gap in these integer steps is taken to be an exact valuation. -/
theorem separation {M : Type*} {τ a : ℕ} (F : M → B) (m₀ : M) (fails : M → Prop)
    (hint : F m₀ ∈ R)
    (hseed : (2 ^ τ : ℕ) • F m₀ ∉ filtration.level a)
    (hfail : ∀ m, fails m → (2 ^ τ : ℕ) • F m ∈ filtration.level a) :
    τ < a ∧ F m₀ ∉ filtration.level (a - τ) ∧
      ∀ m, fails m → F m ∈ filtration.level (a - τ) := by
  have hτ : τ < a := by
    by_contra! h
    apply hseed
    apply filtration.anti h
    rw [shift_iff (le_refl τ), Nat.sub_self, mem_level_zero]
    exact hint
  exact ⟨hτ, mt (shift_iff hτ.le _).mpr hseed,
    fun m hm => (shift_iff hτ.le _).mp (hfail m hm)⟩

/-- The intersection of a filtration level with the integral subring
is its principal ideal generated by the corresponding power of two. -/
theorem coe_mem_level_iff (a : ℕ) (r : R) :
    (r : B) ∈ filtration.level a ↔ r ∈ (Ideal.span {(2 : R) ^ a} : Ideal R) := by
  rw [mem_power_iff, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, h⟩
    refine ⟨u, Subtype.ext ?_⟩
    change R.subtype r = R.subtype ((2 : R) ^ a * u)
    rw [map_mul, map_pow, map_ofNat]
    exact h
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    change R.subtype ((2 : R) ^ a * u) = _
    rw [map_mul, map_pow, map_ofNat]
    rfl

/-- The same scalar inclusion in the quotient *ring* of integers.
This version admits multiplication by the integral character values. -/
def integralInclusion (a : ℕ) :
    ZMod (2 ^ a) →+ (R ⧸ (Ideal.span {(2 : R) ^ a} : Ideal R)) :=
  ZMod.lift (2 ^ a) ⟨Int.castAddHom _, by
    let I : Ideal R := Ideal.span {(2 : R) ^ a}
    change ((((2 ^ a : ℕ) : ℤ)) : R ⧸ I) = 0
    have h : Ideal.Quotient.mk I ((2 : R) ^ a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_pow, map_ofNat] at h
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
    exact h⟩

theorem integralInclusion_cast (a : ℕ) (m : ℤ) :
    integralInclusion a (m : ZMod (2 ^ a)) =
      (m : R ⧸ (Ideal.span {(2 : R) ^ a} : Ideal R)) :=
  ZMod.lift_coe _ _ m

/-- Compare an integral coefficient against a residue in either quotient. -/
theorem integral_lift_iff (a : ℕ) (r : R) (y : ZMod (2 ^ a)) :
    Ideal.Quotient.mk (Ideal.span {(2 : R) ^ a}) r = integralInclusion a y ↔
      (filtration.level a).mkQ (r : B) = inclusion a y := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
  rw [integralInclusion_cast, inclusion_cast,
    ← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : R) ^ a})),
    Ideal.Quotient.eq, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← coe_mem_level_iff]
  change R.subtype (r - (m : R)) ∈ filtration.level a ↔ _
  rw [map_sub, map_intCast]
  rfl

theorem integralInclusion_injective (a : ℕ) : Function.Injective (integralInclusion a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  have h : Ideal.Quotient.mk (Ideal.span {(2 : R) ^ a}) 0 = integralInclusion a y := by
    rw [map_zero, hy]
  apply inclusion_injective a
  rw [map_zero, ← (integral_lift_iff a 0 y).mp h]
  simp

#print axioms cardinal
#print axioms equiv
#print axioms embedding
#print axioms integral_of_pow_eq_one
#print axioms enoughRoots
#print axioms lift_primitive
#print axioms embedding_complexCharacter
#print axioms coe_integralCharacter
#print axioms filtration
#print axioms mem_level_zero
#print axioms isClosed_level
#print axioms shift_iff
#print axioms mem_power_iff
#print axioms inclusion_cast
#print axioms inclusion_injective
#print axioms inclusion_order
#print axioms nsmul_lift_iff
#print axioms separation
#print axioms coe_mem_level_iff
#print axioms integralInclusion_cast
#print axioms integral_lift_iff
#print axioms integralInclusion_injective

end PrimeTwists.ComplexAdic
end
