import HList

/-!
# Comparing normalized cyclic quotients by coordinates

Use the multiples of a generator to index the two Vélu sums. A separate
uniqueness argument recovers all five coefficients of a Weierstrass
equation over the complex numbers from its affine points.
-/

noncomputable section

namespace PrimeTwists.Hecke

open Elliptic.Specialize TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

/-- Vélu coordinates indexed by multiples of a generator of prime order. -/
theorem projection_coords {p : ℕ} [Fact p.Prime] {K : Type}
    [Field K] [IsAlgClosed K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (U : W.toAffine.Point) (h : addOrderOf U = p)
    (T : W.toAffine.Point) (hT : T ∉ AddSubgroup.zmultiples U) :
    ((projection W U h).toPointHom T).xCoord =
      ∑ i : Fin p, ((T + i.val • U).xCoord - (i.val • U).xCoord) ∧
    ((projection W U h).toPointHom T).yCoord =
      ∑ i : Fin p, ((T + i.val • U).yCoord - (i.val • U).yCoord) := by
  have hf : IsOfFinAddOrder U := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p, (Fact.out : p.Prime).pos, by rw [← h, addOrderOf_nsmul_eq_zero]⟩
  let e := (finCongr h.symm).trans (finEquivZMultiples hf)
  let : Fintype (AddSubgroup.zmultiples U) := Fintype.ofEquiv (Fin p) e
  obtain ⟨hx, hy⟩ := velu_coords_self (W := W) (AddSubgroup.zmultiples U) T hT
  have he (i : Fin p) : (e i).val = i.val • U := by
    dsimp only [e, Equiv.trans_apply]
    rw [finEquivZMultiples_apply]
    rfl
  refine ⟨hx.trans (Fintype.sum_equiv e _ _ ?_).symm, hy.trans (Fintype.sum_equiv e _ _ ?_).symm⟩
  · intro i
    rw [he]
  · intro i
    rw [he]

#print axioms projection_coords

/-- The discriminant in the y coordinate. -/
private def discY (W : WeierstrassCurve ℂ) (x : ℂ) : ℂ :=
  (W.a₁ * x + W.a₃)^2 + 4 * (x^3 + W.a₂ * x^2 + W.a₄ * x + W.a₆)

private theorem root_equation (W : WeierstrassCurve ℂ) (x d : ℂ)
    (hd : d^2 = discY W x) :
    W.toAffine.Equation x ((d - W.a₁ * x - W.a₃) / 2) := by
  rw [equation_iff]
  unfold discY at hd
  linear_combination hd / 4

/-- An elliptic curve over the complex numbers determines its normalized
Weierstrass equation from its affine points. -/
theorem curve_eq_of_points (W V : WeierstrassCurve ℂ) [W.IsElliptic]
    (h : ∀ T : W.toAffine.Point, T ≠ 0 → V.toAffine.Equation T.xCoord T.yCoord) :
    W = V := by
  have he (x d : ℂ) (hd : d^2 = discY W x) :
      V.toAffine.Equation x ((d - W.a₁ * x - W.a₃) / 2) := by
    have hn := equation_iff_nonsingular.mp (root_equation W x d hd)
    exact h (.some _ _ hn) (Point.some_ne_zero hn)
  -- Subtract the equations at the two roots, without dividing by their
  -- difference. This also gives the identity at branch points.
  have hb (x : ℂ) :
      ((W.a₁ - V.a₁) * x + (W.a₃ - V.a₃)) * discY W x = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (discY W x) (n := 2) (by decide)
    have hp := (equation_iff _ _).mp (he x d hd)
    have hm := (equation_iff _ _).mp (he x (-d) (by rw [neg_sq, hd]))
    linear_combination d * (hm - hp) - ((W.a₁ - V.a₁) * x + (W.a₃ - V.a₃)) * hd
  -- Fourth and third finite differences recover the leading coefficients.
  unfold discY at hb
  have h₁ : W.a₁ = V.a₁ := by
    linear_combination (hb 4 - 4 * hb 3 + 6 * hb 2 - 4 * hb 1 + hb 0) / 96
  simp only [h₁, sub_self, zero_mul, zero_add] at hb
  have h₃ : W.a₃ = V.a₃ := by
    linear_combination (hb 3 - 3 * hb 2 + 3 * hb 1 - hb 0) / 24
  have hc (x : ℂ) :
      (W.a₂ - V.a₂) * x^2 + (W.a₄ - V.a₄) * x + (W.a₆ - V.a₆) = 0 := by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (discY W x) (n := 2) (by decide)
    have hw := (equation_iff _ _).mp (root_equation W x d hd)
    have hv := (equation_iff _ _).mp (he x d hd)
    rw [← h₁, ← h₃] at hv
    linear_combination hv - hw
  refine WeierstrassCurve.ext h₁ ?_ h₃ ?_ ?_
  · linear_combination (hc 1 + hc (-1) - 2 * hc 0) / 2
  · linear_combination (hc 1 - hc (-1)) / 2
  · linear_combination hc 0

#print axioms curve_eq_of_points

end PrimeTwists.Hecke
