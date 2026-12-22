import Mathlib

/-!
# The two-marked mean, stated using Mathlib alone

This file has no imports from the proof. The definitions specify the label
measure, all the maps in the cocycle description of the 2-Selmer group,
and the assertion about the mean. Solution.lean proves this proposition.
-/

noncomputable section
open Filter Topology WeierstrassCurve.Affine
open scoped Classical
namespace MarkedMean

abbrev Label := ℤ × ℤ × ℤ × ℤ

/-- The equation y² + (ax+b)y = (x-r)(x-s)(x-h), h = -r-s. -/
def curve (A : Label) : WeierstrassCurve ℤ :=
  let (a,b,r,s) := A
  let h := -r-s
  ⟨a, 0, b, r*s + r*h + s*h, - (r*s*h)⟩

def interval (u : ℝ) := Finset.Icc ⌈-u⌉ ⌊u⌋

/-- Every ordered integral label of nonzero discriminant, once. -/
def box (H : ℝ) : Finset Label :=
  (interval H ×ˢ interval (H^3) ×ˢ interval (H^2) ×ˢ interval (H^2)).filter
    fun A => |(A.2.2.1 : ℝ) + (A.2.2.2 : ℝ)| ≤ H^2 ∧ (curve A).Δ ≠ 0

abbrev Qbar := AlgebraicClosure ℚ
abbrev G := Qbar ≃ₐ[ℚ] Qbar
abbrev E (A : Label) (F : Type) [Field F] :=
  ((curve A).toAffine.baseChange F).Point
abbrev Cochain (A : Label) := G → E A Qbar
def act (A : Label) (σ : G) : E A Qbar →+ E A Qbar :=
  Point.map (W' := (curve A).toAffine) σ.toAlgHom

/-- A continuous cocycle with values in the discrete two-torsion. -/
def cocycle {A : Label} (z : Cochain A) : Prop :=
  IsLocallyConstant z ∧ (∀ σ, z σ + z σ = 0) ∧
    ∀ σ τ, z (σ * τ) = z σ + act A σ (z τ)

/-- At a completion F, allow coboundaries in the full geometric point
group. We require the condition for every choice of embedding. -/
def locallyTrivial (F : Type) [Field F] [CharZero F] {A : Label} (z : Cochain A) : Prop :=
  ∀ ι : Qbar →ₐ[ℚ] AlgebraicClosure F,
    letI : Algebra Qbar (AlgebraicClosure F) := ι.toRingHom.toAlgebra
    let action (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
        E A (AlgebraicClosure F) →+ E A (AlgebraicClosure F) :=
      Point.map (W' := (curve A).toAffine) (τ.restrictScalars ℚ).toAlgHom
    ∃ P : E A (AlgebraicClosure F), ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Point.map (W' := (curve A).toAffine) ι (z ((τ.restrictScalars ℚ).restrictNormal Qbar)) =
        action τ P - P

def admissible {A : Label} (z : Cochain A) : Prop :=
  cocycle z ∧ locallyTrivial ℝ z ∧
    ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
                      locallyTrivial (Padic p.val) z

/-- Globally, divide only by coboundaries of two-torsion points. -/
def classes (A : Label) : Setoid {z : Cochain A // admissible z} where
  r f g := ∃ T : E A Qbar, T + T = 0 ∧ ∀ σ, g.val σ - f.val σ = act A σ T - T
  iseqv := by
    constructor
    · exact fun f => ⟨0,by simp,fun σ => by simp⟩
    · rintro f g ⟨T,hT,h⟩
      exact ⟨-T,by rw [← neg_add,hT,neg_zero],fun σ => by
        rw [← neg_sub (g.val σ),h,map_neg]
        abel⟩
    · rintro f g k ⟨P,hP,h⟩ ⟨Q,hQ,h'⟩
      refine ⟨P+Q,?_,fun σ => ?_⟩
      · rw [add_add_add_comm,hP,hQ,zero_add]
      · rw [← sub_add_sub_cancel (k.val σ) (g.val σ) (f.val σ),h',h,map_add]
        abel

abbrev Sel₂ (A : Label) := Quotient (classes A)

def mean (B : Finset Label) : ℝ :=
  (∑ A ∈ B, (Nat.card (Sel₂ A) : ℝ)) / B.card

def residue (m : ℕ) (A : Label) : ZMod m × ZMod m × ZMod m × ZMod m :=
  (A.1, A.2.1, A.2.2.1, A.2.2.2)

/-- Theorem 1.1. Height at most H¹², no quotient on labels, no minimality test. -/
def Conclusion : Prop :=
  (∀ A : Label, (curve A).Δ ≠ 0 → Finite (Sel₂ A)) ∧
  Tendsto (fun H => mean (box H)) atTop (𝓝 12) ∧
  ∀ (m : ℕ) [NeZero m] (U : Finset (ZMod m × ZMod m × ZMod m × ZMod m)), U.Nonempty →
    Tendsto (fun H => mean ((box H).filter fun A => residue m A ∈ U)) atTop (𝓝 12)

end MarkedMean
