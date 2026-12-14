module

public import PrimeTwists.IsogenyTwoBasic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

@[expose] public section

/-!
# Coordinates of the quotient by the point (0,0)

The map is given by two rational functions with poles over infinity and
the chosen point. We check the equation, both poles and reduction at
every other point. The pointed morphism construction then supplies
additivity without a case split on coincident chords and tangents.
-/

noncomputable section
namespace PrimeTwists.IsogenyTwo

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine TauCeti

section Formulas

variable {F : Type*} [Field F]

def X (a b x : F) := x + a + b / x
def Y (b x y : F) := y * (1 - b / x ^ 2)

/-- The change of variables on the complement of the poles. -/
theorem equation_XY {a b x y : F} (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    Y b x y ^ 2 = X a b x ^ 3 + (-2 * a) * X a b x ^ 2 + (a ^ 2 - 4 * b) * X a b x := by
  unfold X Y
  rw [mul_pow, hy]
  field_simp
  ring

end Formulas

section Reduction

variable {F E Γ : Type*} [Field F] [Field E] [Algebra F E]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) [v.IsTrivialOn F]

/-- A function is regular with prescribed value at the place. -/
def Near (f : E) (a : F) : Prop := v (f - algebraMap F E a) < 1

namespace Near

open Valuation.IsTrivialOn

variable {v} {f g : E} {a b : F}

theorem constant (v : Valuation E Γ) (a : F) : Near v (algebraMap F E a) a := by
  simp [Near]

omit [v.IsTrivialOn F] in
theorem add (h : Near v f a) (h' : Near v g b) : Near v (f + g) (a + b) := by
  unfold Near
  rw [map_add, add_sub_add_comm]
  exact v.map_add_lt h h'

omit [v.IsTrivialOn F] in
theorem sub (h : Near v f a) (h' : Near v g b) : Near v (f - g) (a - b) := by
  unfold Near
  rw [map_sub (algebraMap F E), sub_sub_sub_comm]
  exact v.map_sub_lt h h'

theorem bound (h : Near v f a) : v f ≤ 1 := by
  have he := v.map_add_le (show v (f - algebraMap F E a) ≤ 1 from le_of_lt h)
    (valuation_algebraMap_le_one v a)
  simpa only [sub_add_cancel] using he

theorem unit (h : Near v f a) (ha : a ≠ 0) : v f = 1 := by
  have he : v (algebraMap F E a) = 1 := eq_one a ha
  exact (v.map_eq_of_sub_lt (show v (f - algebraMap F E a) < _ from he.symm ▸ h)).trans he

theorem mul (h : Near v f a) (h' : Near v g b) : Near v (f * g) (a * b) := by
  unfold Near
  rw [map_mul, show f * g - algebraMap F E a * algebraMap F E b =
    (f - algebraMap F E a) * g + algebraMap F E a * (g - algebraMap F E b) by ring]
  apply v.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h'.bound) h
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_algebraMap_le_one v a)) h'

theorem div (h : Near v f a) (h' : Near v g b) (hb : b ≠ 0) :
    Near v (f / g) (a / b) := by
  have hg : g ≠ 0 := by
    intro he
    have := h'.unit hb
    simp [he] at this
  have hb' : algebraMap F E b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hb
  have hl := (h.mul (constant v b)).sub ((constant v a).mul h')
  have hn : v (f * algebraMap F E b - algebraMap F E a * g) < 1 := by
    simpa [Near] using hl
  unfold Near
  rw [map_div₀, div_sub_div _ _ hg hb', map_div₀, map_mul, h'.unit hb,
    show v (algebraMap F E b) = 1 from eq_one b hb, one_mul, div_one]
  rwa [mul_comm g]

/-- Evaluation of both quotient coordinates at a regular affine place. -/
theorem coordinates (h : Near v f a) (h' : Near v g b) (ha : a ≠ 0) (A B : F) :
    Near v (X (algebraMap F E A) (algebraMap F E B) f) (X A B a) ∧
    Near v (Y (algebraMap F E B) f g) (Y B a b) := by
  have ho : Near v (1 : E) (1 : F) := by simp [Near]
  refine ⟨(h.add (constant v A)).add ((constant v B).div h ha), ?_⟩
  unfold Y
  rw [sq, sq]
  exact h'.mul (ho.sub ((constant v B).div (h.mul h) (mul_ne_zero ha ha)))

end Near

open Valuation.IsTrivialOn

theorem pole_at_infinity (a b : F) {x : E} (hx : 1 < v x) :
    1 < v (X (algebraMap F E a) (algebraMap F E b) x) := by
  have ha : v (x + algebraMap F E a) = v x :=
    v.map_add_eq_of_lt_left ((valuation_algebraMap_le_one v a).trans_lt hx)
  have hb : v (algebraMap F E b / x) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ ((valuation_algebraMap_le_one v b).trans hx.le) zero_le
  unfold X
  rw [v.map_add_eq_of_lt_left (hb.trans_lt (ha.symm ▸ hx)), ha]
  exact hx

theorem pole_at_origin (a b : F) (hb : b ≠ 0) {x : E} (hne : x ≠ 0) (hx : v x < 1) :
    1 < v (X (algebraMap F E a) (algebraMap F E b) x) := by
  have ha : v (x + algebraMap F E a) ≤ 1 := v.map_add_le hx.le (valuation_algebraMap_le_one v a)
  have ht : 1 < v (algebraMap F E b / x) := by
    rw [map_div₀, show v (algebraMap F E b) = 1 from eq_one b hb]
    exact (one_lt_div₀ (v.pos_iff.mpr hne)).mpr hx
  unfold X
  rw [v.map_add_eq_of_lt_right (ha.trans_lt ht)]
  exact ht

end Reduction

#print axioms equation_XY
#print axioms Near.coordinates
#print axioms pole_at_infinity
#print axioms pole_at_origin

end PrimeTwists.IsogenyTwo
