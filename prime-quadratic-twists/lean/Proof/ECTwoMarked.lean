import ECBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Distinct marked parameters for points of order two

With A = 12x + b₂, a nonzero point of order two gives a root of
A³ − 3c₄A − 2c₆. The parameter determines A² when c₄ ≠ 0. Two opposite
roots would force c₆ = 0, accounting for the second exceptional j.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

variable {K : Type} [Field K]

def mark (W : WeierstrassCurve K) (P : W.toAffine.Point) : K :=
  let a := 3 * P.xCoord + W.b₂ / 4
  let b := 3 * P.xCoord ^ 2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2
  16 * (a^2 - 4*b) / b

private def shifted (W : WeierstrassCurve K) (P : W.toAffine.Point) : K :=
  12 * P.xCoord + W.b₂

variable [CharZero K] {W : WeierstrassCurve K}

private theorem mark_relations (P : W.toAffine.Point)
    (hP : (2 : ℕ) • P = 0) (hP0 : P ≠ 0) :
    (mark W P + 16) * (shifted W P ^ 2 - W.c₄) = 48 * W.c₄ ∧
    shifted W P ^ 3 - 3 * W.c₄ * shifted W P = 2 * W.c₆ := by
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at hP
  have hy := Point.yCoord_neg hP0
  rw [hP, negY] at hy
  have ht : 2 * P.yCoord + W.a₁ * P.xCoord + W.a₃ = 0 := by linear_combination hy
  obtain ⟨he, hd⟩ := (nonsingular_iff' _ _).mp (Point.nonsingular_coords hP0)
  rw [equation_iff'] at he
  constructor
  · let a := 3 * P.xCoord + W.b₂ / 4
    let b := 3 * P.xCoord ^ 2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2
    have hb : b ≠ 0 := by
      intro h
      apply hd.resolve_right (not_not.mpr ht)
      dsimp [b, b₂, b₄] at h
      linear_combination W.a₁ / 2 * ht - h
    change (16 * (a^2 - 4*b) / b + 16) * (shifted W P ^ 2 - W.c₄) = _
    field_simp
    dsimp [a, b, shifted, c₄]
    ring
  · have hc : 4 * P.xCoord^3 + W.b₂ * P.xCoord^2 + 2 * W.b₄ * P.xCoord + W.b₆ = 0 := by
      rw [b₂, b₄, b₆]
      linear_combination (2 * P.yCoord + W.a₁ * P.xCoord + W.a₃) * ht - 4 * he
    rw [shifted, c₄, c₆]
    linear_combination 432 * hc

/-- Away from the two exceptional j-invariants the marked parameter
separates distinct nonzero points of order two. -/
theorem mark_ne [W.IsElliptic] (P Q : W.toAffine.Point)
    (hP : (2 : ℕ) • P = 0) (hP0 : P ≠ 0) (hQ : (2 : ℕ) • Q = 0) (hQ0 : Q ≠ 0)
    (hne : P ≠ Q) (hj : W.j ≠ 0) (hj' : W.j ≠ 1728) :
    mark W P ≠ mark W Q := by
  intro h
  obtain ⟨hp, cp⟩ := mark_relations P hP hP0
  obtain ⟨hq, cq⟩ := mark_relations Q hQ hQ0
  rw [h] at hp
  have h4 : W.c₄ ≠ 0 := mt W.j_eq_zero hj
  have hm : mark W Q + 16 ≠ 0 :=
    left_ne_zero_of_mul (hp.symm ▸ mul_ne_zero (by norm_num : (48 : K) ≠ 0) h4)
  have hs := sub_left_inj.mp (mul_left_cancel₀ hm (hp.trans hq.symm))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hx | hx
  · rw [shifted, shifted, add_left_inj] at hx
    have he := mul_left_cancel₀ (by norm_num : (12 : K) ≠ 0) hx
    rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at hQ
    exact hne ((Point.eq_or_eq_neg_of_xCoord_eq hP0 hQ0 he).elim id (fun h => h.trans hQ))
  · apply hj'
    rw [W.j_eq_1728_iff]
    rw [hx] at cp
    linear_combination -(cp + cq) / 4

#print axioms mark_ne

end PrimeTwists.Elliptic.Specialize
