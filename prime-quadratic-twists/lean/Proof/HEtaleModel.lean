import KDQuotMarks
import ECChangeCoords

/-!
# A good equation detected by two-torsion

Complete the square and choose the scale and origin of the abscissa.
If the three nonzero two-torsion points then have integral abscissas
with unit differences, the discriminant is a unit.
-/

noncomputable section
namespace PrimeTwists.Hecke.Etale

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize Descent.Quotient
open scoped Classical WeierstrassCurve

theorem change (V : WeierstrassCurve Tate.K) [V.IsElliptic]
    (c r : Tate.K) (hc : c ≠ 0) :
    ∃ (W : WeierstrassCurve Tate.K) (_ : W.IsElliptic) (e : Isogeny V.toAffine W.toAffine),
      W.a₁ = 0 ∧ W.a₃ = 0 ∧ e.degree = 1 ∧
      ∀ P, P ≠ 0 → e.toPointHom P ≠ 0 ∧ (e.toPointHom P).xCoord = c * (P.xCoord - r) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by decide)
  have hu' : u ≠ 0 := fun h ↦ inv_ne_zero hc (by rw [← hu, h]; norm_num)
  let C : VariableChange Tate.K := ⟨Units.mk0 u hu', r, -V.a₁/2, -(V.a₃ + r*V.a₁)/2⟩
  let e : Isogeny V.toAffine (C • V).toAffine := variableChangeIsogeny C rfl
  have he : e.degree = 1 := degree_variableChangeIsogeny C rfl
  refine ⟨C • V, inferInstance, e, ?_, ?_, he, ?_⟩
  · rw [variableChange_a₁]
    change u⁻¹ * (V.a₁ + 2 * (-V.a₁/2)) = 0
    ring
  · rw [variableChange_a₃]
    change u⁻¹ ^ 3 * (V.a₃ + r*V.a₁ + 2 * (-(V.a₃ + r*V.a₁)/2)) = 0
    ring
  intro P hP
  have hn : e.toPointHom P ≠ 0 := by
    have hd := pointMap_dual_pointMap e P
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom, Hom.pointMap_ofIsogeny_eq_toPointHom,
      he, one_smul] at hd
    intro hz
    rw [hz, map_zero] at hd
    exact hP hd.symm
  have hx := ((changed_iff C rfl P hP (e.toPointHom P) hn).mpr rfl).1
  change P.xCoord = u^2 * (e.toPointHom P).xCoord + r at hx
  refine ⟨hn, ?_⟩
  rw [hx, add_sub_cancel_right, ← mul_assoc, hu, mul_inv_cancel₀ hc, one_mul]

private theorem discr (d : Tate.K) (x : Fin 3 → Tate.K) :
    (model d 0 0 x).Δ = 2^4 * ((x 0 - x 1)*(x 0 - x 2)*(x 1 - x 2))^2 := by
  simp only [model, Δ, b₂, b₄, b₆, b₈]
  ring

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

theorem good (s : Fibre B p) (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (P : Fin 3 → W.toAffine.Point)
    (hn : ∀ i, P i ≠ 0) (ht : ∀ i, P i + P i = 0)
    (hi : ∀ i, s.v (P i).xCoord ≤ 1)
    (hu : ∀ i j, i ≠ j → s.v ((P i).xCoord - (P j).xCoord) = 1) :
    ∃ _ : W.IsIntegral s.v.valuationSubring, (integralModel s.v.valuationSubring W).IsElliptic := by
  obtain ⟨d,hd⟩ := half s
  let ι := algebraMap s.v.valuationSubring Tate.K
  let x : Fin 3 → s.v.valuationSubring := fun i ↦ ⟨(P i).xCoord, hi i⟩
  have hx : Function.Injective (ι ∘ x) := by
    intro i j h
    change (P i).xCoord = (P j).xCoord at h
    by_contra hn'
    have hh := hu i j hn'
    rw [h, sub_self, map_zero] at hh
    exact zero_ne_one hh
  have hd' : 2 * ι d = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg ι hd
  have hm := model_eq W _ _ _ hd' h₁ h₃ _ hx (fun i ↦ ⟨P i, hn i, ht i, rfl⟩)
  have hi' : W.IsIntegral s.v.valuationSubring := by
    refine ⟨⟨model d 0 0 x, ?_⟩⟩
    change W = (model d 0 0 x).map ι
    rw [model_map, map_zero]
    exact hm
  have h2 : s.v 2 = 1 := by
    have hh : IsUnit (2 : s.v.valuationSubring) :=
      (residue_ne_zero_iff_isUnit _).mp (by rw [map_ofNat]; exact s.two_ne)
    simpa only [map_ofNat] using
      (Valuation.valuationSubring.integers s.v).isUnit_iff_valuation_eq_one.mp hh
  refine ⟨hi', ?_⟩
  rw [isElliptic_iff, (Valuation.valuationSubring.integers s.v).isUnit_iff_valuation_eq_one,
    integralModel_Δ_eq, hm, discr]
  change s.v ((2 : Tate.K)^4 * (((P 0).xCoord - (P 1).xCoord) *
    ((P 0).xCoord - (P 2).xCoord) * ((P 1).xCoord - (P 2).xCoord))^2) = 1
  rw [map_mul, map_pow, h2, map_pow, map_mul, map_mul, hu 0 1 (by decide), hu 0 2 (by decide),
    hu 1 2 (by decide), one_pow, one_mul, one_mul, one_mul, one_pow]

end PrimeTwists.Hecke.Etale
