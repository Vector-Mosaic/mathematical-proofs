import WitnessGlobal

/-! The tangent discriminant detects halves of the marked points.
A half over ℚₚ would give an integral slope, hence a root modulo p. -/

noncomputable section
open WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

/-- Discriminant after removing the intersection (t,0) from the chord y = m(x - t).
Here a,b,c are the coefficients a₁,a₃,a₄, and a₂ is zero. -/
def quartic {K : Type} [CommRing K] (a b c t m : K) : K :=
  (m^2+a*m-t)^2 - 4*(t^2+c+t*m^2-b*m)

lemma tangent_of_double {K : Type} [Field K] [DecidableEq K]
    {W : Affine K} (ha : W.a₂ = 0) {t : K} (hP : W.Nonsingular t 0)
    (h : ∃ R : W.Point, R+R = Affine.Point.some _ _ hP) :
    ∃ m : K, quartic W.a₁ W.a₃ W.a₄ t m = 0 := by
  obtain ⟨R,hR⟩ := h
  have hn : -R + -R = -Affine.Point.some _ _ hP := by rw [← neg_add,hR]
  generalize -R = S at hn
  rcases S with _ | ⟨X,Y,hS⟩
  · change (0 : W.Point) + 0 = -_ at hn
    rw [zero_add, eq_neg_iff_add_eq_zero,zero_add] at hn
    exact False.elim (Affine.Point.some_ne_zero hP hn)
  have hy : Y ≠ W.negY X Y := by
    intro he
    rw [Affine.Point.add_self_of_Y_eq he] at hn
    exact Affine.Point.some_ne_zero hP (by simpa using hn.symm)
  let m := W.slope X X Y Y
  have hs : m*(Y-W.negY X Y) = 3*X^2+W.a₄-W.a₁*Y := by
    unfold m
    rw [Affine.slope_of_Y_ne rfl hy,div_mul_cancel₀ _ (sub_ne_zero.mpr hy),ha]
    ring
  rw [Affine.Point.add_self_of_Y_ne' hy, neg_inj, Affine.Point.some.injEq] at hn
  obtain ⟨hu,hv⟩ := hn
  change W.addX X X m = t at hu
  change m*(W.addX X X m-X)+Y = 0 at hv
  rw [hu] at hv
  rw [Affine.addX,ha,sub_zero] at hu
  rw [Affine.negY] at hs
  have hX : X^2 = t^2+W.a₄+t*m^2-W.a₃*m := by
    linear_combination hs - (2*m+W.a₁)*hv - (2*X-t)*hu
  refine ⟨m,?_⟩
  unfold quartic
  linear_combination (m^2+W.a₁*m-t+2*X)*hu + 4*hX

open Polynomial in
lemma tangent_integral {a b c t : ℤ_[p]} {m : ℚ_[p]}
    (h : quartic (a : ℚ_[p]) b c t m = 0) : _root_.IsIntegral ℤ_[p] m := by
  let f : ℤ_[p][X] := X^4 + (C (2*a)*X^3 + C (a^2-6*t)*X^2 +
    C (4*b-2*a*t)*X + C (-3*t^2-4*c))
  refine ⟨f,?_,?_⟩
  · unfold f
    apply monic_X_pow_add
    compute_degree
    norm_num
  · simp only [f,eval₂_pow,eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
    simp only [map_pow,map_ofNat,map_sub,map_mul,map_neg]
    change quartic (algebraMap ℤ_[p] ℚ_[p] a) (algebraMap ℤ_[p] ℚ_[p] b)
      (algebraMap ℤ_[p] ℚ_[p] c) (algebraMap ℤ_[p] ℚ_[p] t) m = 0 at h
    unfold quartic at h
    linear_combination h

theorem reduce_tangent_local {a b c t : ℤ_[p]} (m : ℚ_[p])
    (h : quartic (a : ℚ_[p]) b c t m = 0) :
    ∃ z : ZMod p, quartic (PadicInt.toZMod a) (PadicInt.toZMod b)
      (PadicInt.toZMod c) (PadicInt.toZMod t) z = 0 := by
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (tangent_integral h)
  have he : quartic a b c t z = 0 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    simp only [quartic,map_zero,map_pow,map_mul,map_add,map_sub,map_ofNat]
    exact h
  refine ⟨PadicInt.toZMod z,?_⟩
  simpa only [quartic,map_zero,map_pow,map_mul,map_add,map_sub,map_ofNat] using
    congrArg (PadicInt.toZMod (p := p)) he

theorem reduce_tangent {a b c t : ℤ} (m : ℚ_[p])
    (h : quartic (a : ℚ_[p]) b c t m = 0) :
    ∃ z : ZMod p, quartic (a : ZMod p) b c t z = 0 := by
  have he := reduce_tangent_local (a := a) (b := b) (c := c) (t := t) m (by simpa using h)
  simpa using he

#print axioms tangent_of_double
#print axioms reduce_tangent
end TwoMarked.Witness
