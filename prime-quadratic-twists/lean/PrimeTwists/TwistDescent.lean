module

public import PrimeTwists.Silverman
public import PrimeTwists.Quadratic
public import PrimeTwists.Tate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

@[expose] public section

/-!
# Rational descent along a quadratic twist

The short twist by d has coefficients d²a and d³b. Fixing a square root u
of d identifies it with the original curve by dividing the two coordinates
by u² and u³. Galois conjugation of that group isomorphism introduces the
quadratic sign. Consequently a geometric point transforming by the sign
comes from a rational point of exactly the same order on the twist.
-/

noncomputable section

namespace PrimeTwists.Tate

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine

/-- Descent of a geometric point fixed by the full Galois group. -/
theorem rational_of_fixed (E : WeierstrassCurve ℚ) (P : Points E)
    (h : ∀ g : GQ, act E g P = P) : ∃ R : E.toAffine.Point, rational E R = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, map_zero _⟩
  have he (g : GQ) : g x = x ∧ g y = y := Point.some.inj (h g)
  obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr
    (fun g => (he g).1)
  obtain ⟨y₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) y).mpr
    (fun g => (he g).2)
  simp only [← Algebra.ofId_apply] at hxy ⊢
  exact ⟨.some x₀ y₀ ((baseChange_nonsingular E (f := Algebra.ofId ℚ K)
    (FaithfulSMul.algebraMap_injective ℚ K) x₀ y₀).mp hxy), rfl⟩

variable (B : ShortCurve) {d : ℤ} (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d)

def changeTwist : WeierstrassCurve.VariableChange K :=
  ⟨(Units.mk0 q.root q.root_ne_zero)⁻¹, 0, 0, 0⟩

theorem changeTwist_eq :
    (B.twist d hd).model.baseChange K = changeTwist q • B.model.baseChange K :=
  B.twist_over_splitting_field d hd (Units.mk0 q.root q.root_ne_zero)
    (by simpa only [Units.val_mk0, map_intCast] using q.square)

/-- The geometric twisting isomorphism, directed from the twist to B. -/
def twistEquiv : Points (B.twist d hd).model ≃+ Points B.model :=
  (AddEquiv.cast (M := fun E : WeierstrassCurve K => E.toAffine.Point)
    (changeTwist_eq B hd q)).trans
      (Point.addEquivVariableChange (B.model.baseChange K) (changeTwist q))

theorem twistEquiv_some {x y : K}
    (h : ((B.twist d hd).model.baseChange K).toAffine.Nonsingular x y) :
    twistEquiv B hd q (.some x y h) = .some (q.root⁻¹ ^ 2 * x) (q.root⁻¹ ^ 3 * y) (by
      have hp := (variableChange_nonsingular (B.model.baseChange K) (changeTwist q) x y).mpr
        (show (changeTwist q • B.model.baseChange K).toAffine.Nonsingular x y from
          changeTwist_eq B hd q ▸ h)
      simpa only [changeTwist, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul,
        add_zero] using hp) := by
  rw [twistEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply, Point.cast_some (changeTwist_eq B hd q),
    Point.coe_addEquivVariableChange, Point.equivVariableChange_some, Point.some.injEq]
  simp [changeTwist]

/-- The isomorphism intertwines the two Galois actions up to the sign
of the chosen root. -/
theorem twistEquiv_act (g : GQ) (P : Points (B.twist d hd).model) :
    twistEquiv B hd q (act _ g P) = (q.χ g : ℤ) • act _ g (twistEquiv B hd q P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero, map_zero, map_zero]
    exact (zsmul_zero (q.χ g : ℤ)).symm
  change twistEquiv B hd q (Point.map g.toAlgHom (.some x y h)) =
    (q.χ g : ℤ) • Point.map g.toAlgHom (twistEquiv B hd q (.some x y h))
  rw [Point.map_some, twistEquiv_some, twistEquiv_some, Point.map_some]
  rcases Int.units_eq_one_or (q.χ g) with hg | hg
  · simp [hg, (q.fix_iff g).mpr hg]
  · rw [hg, Units.val_neg, Units.val_one, neg_one_smul, Point.neg_some, Point.some.injEq]
    simp [(q.neg_iff g).mpr hg, negY, ShortCurve.model, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, show (-q.root) ^ 3 = -(q.root ^ 3) by ring]

/-- Every sign eigenpoint descends, including points of order two and
the identity. An infinite order is encoded by zero on both sides. -/
theorem twist_descent (W : Points B.model)
    (hW : ∀ g : GQ, act B.model g W = (q.χ g : ℤ) • W) :
    ∃ R : (B.twist d hd).model.toAffine.Point,
      twistEquiv B hd q (rational _ R) = W ∧ addOrderOf R = addOrderOf W := by
  let e := twistEquiv B hd q
  have hfixed (g : GQ) : act _ g (e.symm W) = e.symm W := by
    apply e.injective
    rw [twistEquiv_act, AddEquiv.apply_symm_apply, hW]
    rcases Int.units_eq_one_or (q.χ g) with hg | hg <;> simp [hg]
  obtain ⟨R, hR⟩ := rational_of_fixed _ _ hfixed
  have h : e (rational _ R) = W := hR ▸ e.apply_symm_apply W
  refine ⟨R, h, ?_⟩
  rw [← h]
  exact ((addOrderOf_injective e.toAddMonoidHom e.injective (rational _ R)).trans
    (addOrderOf_injective _ (rational_injective _) R)).symm

section Biquadratic

variable {D : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)
  (Y : Points B.model) (σ : GQ)

/-- When σ negates the first root alone, the sum has the second character
and the difference the first. The hypothesis describes the action above
the field generated by the product of the roots. -/
private theorem eigen_of_flip (hDσ : qD.χ σ = -1) (hdσ : qd.χ σ = 1)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g → act B.model g Y = (qd.χ g : ℤ) • Y) :
    (∀ g : GQ, act B.model g (Y + act B.model σ Y) =
      (qd.χ g : ℤ) • (Y + act B.model σ Y)) ∧
    (∀ g : GQ, act B.model g (Y - act B.model σ Y) =
      (qD.χ g : ℤ) • (Y - act B.model σ Y)) := by
  have hswap (g : GQ) (hg : qD.χ g = -qd.χ g) :
      act B.model g Y = (qd.χ g : ℤ) • act B.model σ Y := by
    have hs : qD.χ (σ⁻¹ * g) = qd.χ (σ⁻¹ * g) := by simp [hg, hDσ, hdσ]
    have ha := congrArg (act B.model σ) (hY _ hs)
    rwa [← act_mul, mul_inv_cancel_left, map_zsmul, map_mul, map_inv, hdσ, inv_one, one_mul] at ha
  apply forall_and.mp
  intro g
  rw [map_add, map_sub, ← act_mul]
  by_cases hg : qD.χ g = qd.χ g
  · rw [hY g hg, hswap (g * σ) (by simp [hg, hDσ, hdσ]), map_mul, hdσ, mul_one, hg,
      zsmul_add, zsmul_sub]
    exact ⟨rfl, rfl⟩
  · have hneg : qD.χ g = -qd.χ g := by
      rcases Int.units_eq_one_or (qD.χ g) with h | h <;>
        rcases Int.units_eq_one_or (qd.χ g) with k | k <;> simp_all only [neg_neg, not_true_eq_false]
    rw [hswap g hneg, hY (g * σ) (by simp [hneg, hDσ, hdσ]), map_mul, hdσ, mul_one,
      hneg, Units.val_neg, neg_smul, zsmul_add, zsmul_sub, neg_sub, add_comm]
    exact ⟨rfl, rfl⟩

/-- Either separating sign pattern suffices, so complex conjugation can be
used regardless of which signed discriminant is negative. -/
theorem biquadratic_eigen (hσ : qD.χ σ * qd.χ σ = -1)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g → act B.model g Y = (qd.χ g : ℤ) • Y) :
    (qD.χ σ = -1 ∧ qd.χ σ = 1 ∧
      (∀ g : GQ, act B.model g (Y + act B.model σ Y) =
        (qd.χ g : ℤ) • (Y + act B.model σ Y)) ∧
      (∀ g : GQ, act B.model g (Y - act B.model σ Y) =
        (qD.χ g : ℤ) • (Y - act B.model σ Y))) ∨
    (qd.χ σ = -1 ∧ qD.χ σ = 1 ∧
      (∀ g : GQ, act B.model g (Y + act B.model σ Y) =
        (qD.χ g : ℤ) • (Y + act B.model σ Y)) ∧
      (∀ g : GQ, act B.model g (Y - act B.model σ Y) =
        (qd.χ g : ℤ) • (Y - act B.model σ Y))) := by
  rcases Int.units_eq_one_or (qD.χ σ) with h | h
  · have k : qd.χ σ = -1 := by simpa only [h, one_mul] using hσ
    refine .inr ⟨k, h, eigen_of_flip B qd qD Y σ k h ?_⟩
    intro g he
    rw [← he]
    exact hY _ he.symm
  · have k : qd.χ σ = 1 := by simpa only [h, neg_one_mul, neg_inj] using hσ
    exact .inl ⟨h, k, eigen_of_flip B qD qd Y σ h k hY⟩

end Biquadratic

/-- At least one of the two genuine rational twists has a nontorsion
point mapping exactly to the corresponding sum or difference. -/
theorem biquadratic_descent {D : ℤ} (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    (qD : QuadraticAction D) (qd : QuadraticAction d) (Y : Points B.model) (σ : GQ)
    (hσ : qD.χ σ * qd.χ σ = -1)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g → act B.model g Y = (qd.χ g : ℤ) • Y)
    (hn : addOrderOf Y = 0) :
    (∃ R : (B.twist D hD).model.toAffine.Point, addOrderOf R = 0 ∧
      (twistEquiv B hD qD (rational _ R) = Y + act B.model σ Y ∨
       twistEquiv B hD qD (rational _ R) = Y - act B.model σ Y)) ∨
    (∃ R : (B.twist d hd).model.toAffine.Point, addOrderOf R = 0 ∧
      (twistEquiv B hd qd (rational _ R) = Y + act B.model σ Y ∨
       twistEquiv B hd qd (rational _ R) = Y - act B.model σ Y)) := by
  have h := Kummer.nontorsion_combination hn (act B.model σ Y)
  rcases biquadratic_eigen B qD qd Y σ hσ hY with ⟨_, _, hp, hm⟩ | ⟨_, _, hp, hm⟩
  · rcases h with h | h
    · obtain ⟨R, he, ho⟩ := twist_descent B hd qd _ hp
      exact .inr ⟨R, ho.trans h, .inl he⟩
    · obtain ⟨R, he, ho⟩ := twist_descent B hD qD _ hm
      exact .inl ⟨R, ho.trans h, .inr he⟩
  · rcases h with h | h
    · obtain ⟨R, he, ho⟩ := twist_descent B hD qD _ hp
      exact .inl ⟨R, ho.trans h, .inl he⟩
    · obtain ⟨R, he, ho⟩ := twist_descent B hd qd _ hm
      exact .inr ⟨R, ho.trans h, .inr he⟩

#print axioms twistEquiv
#print axioms twistEquiv_some
#print axioms biquadratic_eigen
#print axioms biquadratic_descent
#print axioms rational_of_fixed
#print axioms twistEquiv_act
#print axioms twist_descent

end PrimeTwists.Tate
