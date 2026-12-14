import ECGoodModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Recovering a Weierstrass equation from the abscissas of its two-torsion

After fixing the first and third coefficients we recover the other three
coefficients from the roots of the cubic obtained by completing the square.
The formula commutes with base change, including reduction.
-/

noncomputable section
namespace PrimeTwists.Descent.Quotient

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {R S : Type} [CommRing R] [CommRing S]

/-- The equation whose completed square has monic cubic with roots x.
Here d is the chosen inverse of 2. -/
def model (d a b : R) (x : Fin 3 → R) : WeierstrassCurve R :=
  ⟨a, -(x 0 + x 1 + x 2) - (a*d)^2, b,
    x 0*x 1 + x 0*x 2 + x 1*x 2 - d*a*b, -(x 0*x 1*x 2) - (b*d)^2⟩

theorem model_map (f : R →+* S) (d a b : R) (x : Fin 3 → R) :
    (model d a b x).map f = model (f d) (f a) (f b) (f ∘ x) := by
  ext <;> simp [model]

variable {K : Type} [Field K]

private theorem quadratic_zero {A B C : K} (x : Fin 3 → K) (hx : Function.Injective x)
    (h : ∀ i, A * (x i)^2 + B * x i + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have aux (i j : Fin 3) (hne : i ≠ j) : A * (x i + x j) + B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne hne))
    linear_combination h i - h j
  have ha : A = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne (show (1 : Fin 3) ≠ 2 by decide)))
    linear_combination aux 0 1 (by decide) - aux 0 2 (by decide)
  have hb := aux 0 1 (by decide)
  simp only [ha, zero_mul, zero_add] at hb
  exact ⟨ha, hb, by simpa [ha, hb] using h 0⟩

private theorem root_value (W : WeierstrassCurve K) [W.IsElliptic] (d : K)
    (hd : 2*d = 1) (P : W.toAffine.Point) (hn : P ≠ 0) (ht : P + P = 0) :
    let x := P.xCoord
    x^3 + (W.a₂ + (W.a₁*d)^2)*x^2 + (W.a₄ + d*W.a₁*W.a₃)*x + W.a₆ + (W.a₃*d)^2 = 0 := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hn rfl).elim
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hr := (Point.isRoot_twoTorsionPolynomial_iff (W := W.toAffine)
    ⟨h2⟩ W.isUnit_Δ.ne_zero x).mpr ⟨y,h,ht⟩
  simp only [Polynomial.IsRoot, twoTorsionPolynomial, Cubic.toPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, b₂, b₄, b₆] at hr
  have h4 : 4*d^2 = 1 := by linear_combination (2*d+1)*hd
  dsimp only
  rw [Point.xCoord_some]
  linear_combination d^2 * hr - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) * h4 - d*W.a₁*W.a₃*x * hd

theorem model_eq (W : WeierstrassCurve K) [W.IsElliptic] (d a b : K)
    (hd : 2*d = 1) (h₁ : W.a₁ = a) (h₃ : W.a₃ = b)
    (x : Fin 3 → K) (hx : Function.Injective x)
    (ht : ∀ i, ∃ P : W.toAffine.Point, P ≠ 0 ∧ P + P = 0 ∧ P.xCoord = x i) :
    W = model d a b x := by
  subst a b
  let L := model d W.a₁ W.a₃ x
  have he (i : Fin 3) : (W.a₂ - L.a₂) * (x i)^2 + (W.a₄ - L.a₄) * x i +
      (W.a₆ - L.a₆) = 0 := by
    obtain ⟨P, hn, ht', hp⟩ := ht i
    have hr := root_value W d hd P hn ht'
    dsimp only at hr
    rw [hp] at hr
    have hz : (x i - x 0) * (x i - x 1) * (x i - x 2) = 0 := by fin_cases i <;> simp
    dsimp only [L, model]
    linear_combination hr - hz
  obtain ⟨h₂,h₄,h₆⟩ := quadratic_zero x hx he
  exact WeierstrassCurve.ext rfl (sub_eq_zero.mp h₂) rfl (sub_eq_zero.mp h₄) (sub_eq_zero.mp h₆)

end PrimeTwists.Descent.Quotient
