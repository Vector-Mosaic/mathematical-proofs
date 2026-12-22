import UpperInertia
import UpperCount
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.TwoDescent

/-! # The rational two-torsion filtration

The first character takes values in the quotient by the fixed line.
Within a fibre the difference of cocycles takes values in the fixed line
itself, and therefore defines a second quadratic character. -/

noncomputable section
open TauCeti TauCeti.ContCohomology WeierstrassCurve
open scoped Classical WeierstrassCurve
namespace TwoMarked.UpperBound
open Selmer.Descent

abbrev Γ := AbsoluteGaloisGroup ℚ
abbrev Tor (x : Label) := (curve x).TorsionCoeff 2

structure Line (x : Label) where
  T : Tor x
  ne : T ≠ 0
  fixed : ∀ g : Γ, g • T = T
  χ : Tor x →+ Mu
  equivariant : ∀ (g : Γ) t, χ (g • t) = g • χ t
  test : ∀ t, χ t = 0 ↔ t = 0 ∨ t = T

variable {x : Label}

theorem hasLine (hΔ : (model x).Δ ≠ 0) (hr : Reducible x) : Nonempty (Line x) := by
  obtain ⟨z,hz⟩ := hr
  let y := -(x.1*z+x.2.1)/2
  let : (curve x).IsElliptic := elliptic hΔ
  have hT : (curve x).toAffine.Nonsingular z y := by
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    change y^2 + x.1*z*y + x.2.1*y = z^3 + ((0:ℤ):ℚ)*z^2 + (model x).a₄*z + (model x).a₆
    simp only [y, model, third]
    simp only [cubic, third] at hz
    push_cast at *
    linear_combination -hz
  have hψ : Polynomial.evalEval z y (curve x).toAffine.polynomialY = 0 := by
    rw [Affine.evalEval_polynomialY]
    change 2*y + x.1*z+x.2.1 = 0
    unfold y
    ring
  have h₂ : IsUnit ((2 : ℕ) : ℚ) := by norm_num
  let χ := (curve x).twoTorsionCharacter hT hψ h₂
  refine ⟨⟨(curve x).twoTorsionCoeff hT hψ, (curve x).twoTorsionCoeff_ne_zero hT hψ,
    ?_, AddMonoidHom.ofClass χ, ?_, ?_⟩⟩
  · intro g
    apply Subtype.ext
    rw [coe_smul_torsionCoeff, coe_twoTorsionCoeff, smul_basePointCoeff]
  · exact fun g t => map_smul χ g t
  · intro t
    change χ t = 0 ↔ _
    rw [twoTorsionCharacter_eq_zero_iff]
    simp only [← coe_twoTorsionCoeff (curve x) hT hψ,ZeroMemClass.coe_eq_zero,Subtype.coe_inj]

abbrev cocycle (z : Selmer.everywhere x) := asCocycle x z

namespace Line

variable (l : Line x)

def quotientChar (z : Selmer.everywhere x) : Char :=
  ⟨fun g => l.χ ((cocycle z).val g), by
    have hz := mem_Z1_iff.mp (cocycle z).property
    refine mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp hz.1, fun g h => ?_⟩
    dsimp only
    rw [hz.2, map_add, l.equivariant]⟩

def sign (v : Tor x) : Mu := if v = 0 then 0 else mu2NegOne

lemma neg_twice : (mu2NegOne : Mu) + mu2NegOne = 0 :=
  Additive.toMul.injective <| Subtype.ext <| Units.ext <| by simp

lemma twice : l.T + l.T = 0 := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add, ← two_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp l.T.property]
  rfl

def kernelChar (z : Selmer.everywhere x) (hz : ∀ g, (l.quotientChar z).val g = 0) : Char :=
  ⟨fun g => sign ((cocycle z).val g), by
    have hc := mem_Z1_iff.mp (cocycle z).property
    refine mem_Z1_iff.mpr ⟨(show Continuous (sign (x := x)) from continuous_of_discreteTopology).comp hc.1, fun g h => ?_⟩
    dsimp only
    rw [hc.2, mu2_smul_eq_self]
    rcases (l.test _).mp (hz g) with hg|hg <;>
      rcases (l.test _).mp (hz h) with hh|hh <;>
      simp [hg,hh,l.ne,l.fixed,l.twice,sign,neg_twice]⟩

theorem sign_inj {v w : Tor x} (hv : l.χ v = 0) (hw : l.χ w = 0)
    (hs : sign v = sign w) : v = w := by
  have hm : (mu2NegOne : Mu) ≠ 0 := mu2NegOne_ne_zero
  rcases (l.test _).mp hv with rfl|rfl <;> rcases (l.test _).mp hw with rfl|rfl <;>
    simp_all only [sign, l.ne, ite_false, ite_true, Ne.symm hm]

end Line

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.hasLine
#print axioms TwoMarked.UpperBound.Line.kernelChar
