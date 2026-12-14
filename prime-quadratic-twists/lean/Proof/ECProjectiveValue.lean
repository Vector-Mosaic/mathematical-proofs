import ECGoodModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-!
# Projective representatives and specialization

A triple for an affine point can have vanishing last coordinate after
reduction. Passing through projective point classes handles this case
and the point at infinity without dividing by a nonunit.
-/

noncomputable section

namespace PrimeTwists.Elliptic.Specialize

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective

variable {K L : Type} [Field K] [Field L] {W : WeierstrassCurve K}

def Represents (P : W.toAffine.Point) (z : Fin 3 → K) : Prop :=
  if P = 0 then z 0 = 0 ∧ z 1 ≠ 0 ∧ z 2 = 0
  else z 0 = P.xCoord * z 2 ∧ z 1 = P.yCoord * z 2 ∧ z 2 ≠ 0

namespace Represents

variable {P Q : W.toAffine.Point} {z : Fin 3 → K}

@[simp] theorem zero : Represents (0 : W.toAffine.Point) z ↔
    z 0 = 0 ∧ z 1 ≠ 0 ∧ z 2 = 0 := by
  rw [Represents, ite_eq_left rfl]

theorem of_ne_zero (h : P ≠ 0) : Represents P z ↔
    z 0 = P.xCoord * z 2 ∧ z 1 = P.yCoord * z 2 ∧ z 2 ≠ 0 := by
  rw [Represents, ite_eq_right h]

@[simp] theorem some {x y : K} {h : W.toAffine.Nonsingular x y} :
    Represents (.some x y h) z ↔ z 0 = x * z 2 ∧ z 1 = y * z 2 ∧ z 2 ≠ 0 := by
  rw [of_ne_zero (Point.some_ne_zero h), Point.xCoord_some, Point.yCoord_some]

theorem map_iff (f : K →+* L) :
    Represents (P.mapAlong f f.injective) (f ∘ z) ↔ Represents P z := by
  rcases P with _ | ⟨x,y,h⟩
  · simp only [← Point.zero_def, Point.mapAlong_zero, zero, Function.comp_apply,
      ne_eq, map_eq_zero_iff f f.injective]
  · simp only [Point.mapAlong_some, some, Function.comp_apply, ← map_mul, f.injective.eq_iff,
      ne_eq, map_eq_zero_iff f f.injective]

theorem iff_class : Represents P z ↔ P.toProjective.point = ⟦z⟧ := by
  rcases P with _ | ⟨x,y,h⟩
  · rw [← Point.zero_def, zero]
    change _ ↔ (⟦![0, 1, 0]⟧ : Projective.PointClass K) = ⟦z⟧
    constructor
    · rintro ⟨hx,hy,hz⟩
      have he : z = z 1 • ![0, 1, 0] := by
        funext i
        fin_cases i <;> simp [hx, hz]
      rw [he, Projective.smul_eq _ (isUnit_iff_ne_zero.mpr hy)]
    · intro he
      obtain ⟨u, hu⟩ := Quotient.exact he.symm
      have he' : z = (u : K) • ![0,1,0] := hu.symm
      rw [he']
      simp
  · rw [some]
    change _ ↔ (⟦![x, y, 1]⟧ : Projective.PointClass K) = ⟦z⟧
    constructor
    · rintro ⟨hx,hy,hz⟩
      have he : z = z 2 • ![x, y, 1] := by
        funext i
        fin_cases i <;> simp [hx, hy, mul_comm]
      rw [he, Projective.smul_eq _ (isUnit_iff_ne_zero.mpr hz)]
    · intro he
      obtain ⟨u, hu⟩ := Quotient.exact he.symm
      have he' : z = (u : K) • ![x,y,1] := hu.symm
      rw [he']
      simp [mul_comm]

theorem unique (h : Represents P z) (h' : Represents Q z) : P = Q :=
  (Projective.Point.toAffineAddEquiv W.toProjective).symm.injective
    (Projective.Point.ext ((iff_class.mp h).trans (iff_class.mp h').symm))

theorem cast {V : WeierstrassCurve K} (e : W = V) (h : Represents P z) :
    Represents ((AddEquiv.cast (M := fun X : WeierstrassCurve K => X.toAffine.Point) e) P) z := by
  subst V
  exact h

end Represents

theorem specializes_projective {B : ShortCurve} {p : ℕ} [Fact p.Prime]
    (s : Fibre B p) (P : Tate.Points B.model) (z : Fin 3 → s.v.valuationSubring)
    (hn : (residue s.v.valuationSubring) ∘ z ≠ 0)
    (h : Represents P ((algebraMap s.v.valuationSubring Tate.K) ∘ z)) :
    Represents (s.red P) ((residue _) ∘ z) := by
  have hu : Module.IsUnimodular s.v.valuationSubring z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hunit : IsUnit (z i) := by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
      exact hi
    exact hunit.isUnimodular_pi
  apply Represents.cast s.eqn
  rw [Represents.iff_class, Point.reductionHom_toProjective_point]
  exact Point.reduction_eq_mk s.v hu (Represents.iff_class.mp h)

#print axioms Represents.unique
#print axioms Represents.map_iff
#print axioms specializes_projective

end PrimeTwists.Elliptic.Specialize
