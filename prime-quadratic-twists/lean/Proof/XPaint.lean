import XRelation

/-!
# The level-eleven parameter on a cyclic subgroup

On doubling the chosen generator the point on the short model of X₁(11)
translates by the point (24, −108). This translation has order five, so
the fivefold multiple descends to the cyclic subgroup.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K]

theorem base_discr (K : Type) [Field K] : (base K).Δ = -(2^12 * 3^12 * 11) := by
  simp only [base, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  ring

theorem base_elliptic (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h11 : (11 : K) ≠ 0) :
    (base K).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, base_discr]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) h11)

variable [(base K).IsElliptic]

theorem paint_nonsingular {a b : K} (hv : valid a b) :
    (base K).toAffine.Nonsingular (x11 a b) (y11 a b) := by
  apply equation_iff_nonsingular.mp
  rw [equation_iff']
  have hb : 1-b ≠ 0 := sub_ne_zero.mpr hv.2.2.2.1.symm
  simp only [base, x11, y11]
  field_simp
  linear_combination 46656 * b^2 * hv.2.2.2.2.2

theorem paint_eq {a b : K} (hv : valid a b) :
    paint a b = Point.some (x11 a b) (y11 a b) (paint_nonsingular hv) := by
  rw [paint, dite_eq_left (paint_nonsingular hv)]

theorem base_two (K : Type) [Field K] [(base K).IsElliptic] : (2 : K) ≠ 0 := by
  have hh := ((isElliptic_iff (base K)).mp inferInstance).ne_zero
  rw [base_discr] at hh
  intro h
  simp [h] at hh

theorem base_three (K : Type) [Field K] [(base K).IsElliptic] : (3 : K) ≠ 0 := by
  have hh := ((isElliptic_iff (base K)).mp inferInstance).ne_zero
  rw [base_discr] at hh
  intro h
  simp [h] at hh

private theorem neg108_ne (K : Type) [Field K] [(base K).IsElliptic] (x : K) :
    (-108 : K) ≠ (base K).toAffine.negY x (-108) := by
  rw [← sub_ne_zero, show (-108 : K) - (base K).toAffine.negY x (-108) =
    -(2^3 * 3^3) by simp only [negY, base]; ring]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (base_two K)) (pow_ne_zero _ (base_three K)))

/-- Translation associated to doubling a level-eleven generator. -/
def shift (K : Type) [Field K] [(base K).IsElliptic] : (base K).toAffine.Point :=
  Point.some 24 (-108) (equation_iff_nonsingular.mp (by
    rw [equation_iff']
    simp only [base]
    ring))

private def twice (K : Type) [Field K] [(base K).IsElliptic] : (base K).toAffine.Point :=
  Point.some (-12) (-108) (equation_iff_nonsingular.mp (by
    rw [equation_iff']
    simp only [base]
    ring))

variable [DecidableEq K]

private theorem shift_twice (K : Type) [Field K] [(base K).IsElliptic] [DecidableEq K] :
    shift K + shift K = twice K := by
  have hy := neg108_ne K 24
  have hℓ : (base K).toAffine.slope 24 24 (-108) (-108) = -6 := by
    rw [slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    simp only [base, negY]
    ring
  rw [shift, Point.add_self_of_Y_ne hy, twice, Point.some.injEq, hℓ]
  simp only [addY, negAddY, addX, negY, base]
  constructor <;> ring

private theorem shift_four (K : Type) [Field K] [(base K).IsElliptic] [DecidableEq K] :
    twice K + twice K = -shift K := by
  have hy := neg108_ne K (-12)
  have hℓ : (base K).toAffine.slope (-12) (-12) (-108) (-108) = 0 := by
    rw [slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    simp only [base, negY]
    ring
  rw [twice, Point.add_self_of_Y_ne hy, shift, Point.neg_some, Point.some.injEq, hℓ]
  simp only [addY, negAddY, addX, negY, base]
  constructor <;> ring

theorem shift_order (K : Type) [Field K] [(base K).IsElliptic] [DecidableEq K] :
    addOrderOf (shift K) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply addOrderOf_eq_prime _ (Point.some_ne_zero _)
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, add_smul, one_smul, mul_smul, two_nsmul, two_nsmul,
    shift_twice, shift_four, neg_add_cancel]

private def sec (a b : K) : K := -6*(a*b+1-2*b)/(1-b)
private def newA (a b : K) : K := (a*(1-b)/(b*(1-a))-1)/(b-1)
private def newB (a b : K) : K := (a-1)/(b-1)

omit [DecidableEq K] in
private theorem xne {a b : K} (hv : valid a b) : (24 : K) ≠ x11 a b := by
  rw [← sub_ne_zero, show 24 - x11 a b = 2^2 * 3^2 * b by unfold x11; ring]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (base_two K)) (pow_ne_zero _ (base_three K)))
    hv.2.2.1

private theorem slope_sec {a b : K} (hv : valid a b) :
    (base K).toAffine.slope 24 (x11 a b) (-108) (y11 a b) = sec a b := by
  rw [slope_of_X_ne (xne hv)]
  apply (div_eq_iff (sub_ne_zero.mpr (xne hv))).mpr
  have hb : 1-b ≠ 0 := sub_ne_zero.mpr hv.2.2.2.1.symm
  unfold y11 x11 sec
  field_simp
  ring

omit [(base K).IsElliptic] [DecidableEq K] in
private theorem x_shift {a b : K} (hv : valid a b) :
    (base K).toAffine.addX 24 (x11 a b) (sec a b) = x11 (newA a b) (newB a b) := by
  have hb : 1-b ≠ 0 := sub_ne_zero.mpr hv.2.2.2.1.symm
  simp only [addX, base, x11, sec, newB, show b-1 = -(1-b) by ring]
  field_simp
  linear_combination 36 * hv.2.2.2.2.2

omit [(base K).IsElliptic] [DecidableEq K] in
private theorem y_shift {a b : K} (hv : valid a b) :
    (base K).toAffine.addY 24 (x11 a b) (-108) (sec a b) =
      y11 (newA a b) (newB a b) := by
  have hb : 1-b ≠ 0 := sub_ne_zero.mpr hv.2.2.2.1.symm
  have ha : 1-a ≠ 0 := sub_ne_zero.mpr hv.2.1.symm
  have hb0 : b ≠ 0 := hv.2.2.1
  have hab : a-b ≠ 0 := sub_ne_zero.mpr hv.2.2.2.2.1
  have he : 1 - newB a b = (a-b)/(1-b) := by
    rw [newB, show b-1 = -(1-b) by ring]
    field_simp
    ring
  rw [addY, negAddY, x_shift hv, y11, he]
  simp only [negY, base, x11, newA, newB, sec, show b-1 = -(1-b) by ring]
  field_simp
  linear_combination 216 * (1-a) * (a-b-1) * hv.2.2.2.2.2

/-- The point obtained after replacing the generator by its double is a
translate on the short model. The two valid pairs come from the two markings. -/
theorem paint_shift {a b a' b' : K} (hv : valid a b) (hv' : valid a' b')
    (he : (a', b') = ((a*(1-b)/(b*(1-a))-1)/(b-1), (a-1)/(b-1))) :
    paint a' b' = shift K + paint a b := by
  change (a', b') = (newA a b, newB a b) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [paint_eq hv', shift, paint_eq hv, Point.add_of_X_ne (xne hv), Point.some.injEq,
    slope_sec hv, x_shift hv, y_shift hv]
  exact ⟨rfl,rfl⟩

variable {W : WeierstrassCurve K}

/-- Doubling the marked point on the source translates its image by (24,−108). -/
theorem paint_double (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    paint (gap (2 • T) 3) (gap (2 • T) 4) = shift K + paint (gap T 3) (gap T 4) := by
  have ht' : addOrderOf ((2 : ℕ) • T) = 11 :=
    Congruent.generator_order ht (by decide) (by decide)
  exact paint_shift (valid_mark (base_two K) ht) (valid_mark (base_two K) ht')
    (double_mark (base_two K) ht)

theorem out_double (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    out (2 • T) = out T := by
  rw [out, paint_double T ht, nsmul_add, ← shift_order K, addOrderOf_nsmul_eq_zero, zero_add,
    shift_order K]
  rfl

private theorem out_power (T : W.toAffine.Point) (ht : addOrderOf T = 11) (j : ℕ) :
    out (2^j • T) = out T := by
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih =>
    rw [pow_succ', mul_smul, out_double _ (Congruent.generator_order ht (by decide)
      (Nat.Coprime.pow_left _ (by decide))), ih]

/-- Every unit modulo eleven is a power of two. -/
private theorem exponent {k : ℕ} (hk : k.Coprime 11) :
    ∃ j : ℕ, k % 11 = 2^j % 11 := by
  have he : ∀ i : Fin 11, i.val ≠ 0 → ∃ j : Fin 10, i.val = 2 ^ j.val % 11 := by decide
  have h0 : k % 11 ≠ 0 := by
    have hg := hk.gcd_eq_one
    rw [Nat.gcd_comm, Nat.gcd_rec] at hg
    intro h
    rw [h] at hg
    contradiction
  obtain ⟨j, hj⟩ := he ⟨_, Nat.mod_lt k (by decide)⟩ h0
  exact ⟨j.val, hj⟩

/-- The fivefold multiple has the same value on every generator of the
marked cyclic group. -/
theorem out_gen (T : W.toAffine.Point) (ht : addOrderOf T = 11)
    (k : ℕ) (hk : k.Coprime 11) : out (k • T) = out T := by
  obtain ⟨j,hj⟩ := exponent hk
  have kill : (11 : ℕ) • T = 0 := ht ▸ addOrderOf_nsmul_eq_zero T
  have red (a : ℕ) : (a % 11) • T = a • T := by
    conv_rhs => rw [← Nat.mod_add_div a 11, add_smul, mul_comm 11, mul_smul, kill,
      nsmul_zero, add_zero]
  rw [← red k, hj, red, out_power T ht]

#print axioms paint_nonsingular
#print axioms shift_order
#print axioms paint_double
#print axioms out_gen
end PrimeTwists.Marked11
