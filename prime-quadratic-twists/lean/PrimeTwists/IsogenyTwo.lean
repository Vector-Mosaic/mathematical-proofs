module

public import PrimeTwists.IsogenyTwoMorphism

@[expose] public section

/-!
# The rational quotient by (0,0) on geometric points

The point map is obtained by extending a morphism over ℚ. Its formulas
give Galois equivariance and show that a point of order four cannot land
on the distinguished 2-torsion point of the target.
-/

noncomputable section
namespace PrimeTwists.IsogenyTwo

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine Tate TauCeti

variable (a b : ℚ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)

theorem model : Model (curve a b).toAffine a b := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A morphism of curves over the rationals. -/
def rationalQuotient : Isogeny.Hom (curve a b).toAffine (target a b).toAffine :=
  letI := target_elliptic a b hb hd
  quotient (model a b) (model (-2 * a) (a ^ 2 - 4 * b))

/-- The homomorphism on geometric points of the base-changed morphism. -/
def φ : Points (curve a b) →+ Points (target a b) :=
  letI := elliptic a b hb hd
  letI := target_elliptic a b hb hd
  ((rationalQuotient a b hb hd).map (algebraMap ℚ K)).pointMapHom

theorem φ_surjective : Function.Surjective (φ a b hb hd) := by
  have := elliptic a b hb hd
  have := target_elliptic a b hb hd
  have hn : (rationalQuotient a b hb hd).map (algebraMap ℚ K) ≠ 0 := by
    rw [Ne, Isogeny.Hom.map_eq_zero_iff]
    exact quotient_ne_zero (model a b) (model (-2 * a) (a ^ 2 - 4 * b))
  intro Q
  obtain ⟨P,hP⟩ := Isogeny.Hom.pointMap_surjective hn Q
  exact ⟨P, (Isogeny.Hom.pointMapHom_apply _ P).trans hP⟩

theorem φ_T : φ a b hb hd (T a b hb) = 0 := by
  have := elliptic a b hb hd
  have := target_elliptic a b hb hd
  unfold φ rationalQuotient T
  rw [quotient_map]
  exact quotient_origin _ _ ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hb) _

/-- Both coordinates at every point outside the kernel. -/
theorem φ_some {x y : K} (h : ((curve a b)⁄K).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ h' : ((target a b)⁄K).toAffine.Nonsingular
        (X (algebraMap ℚ K a) (algebraMap ℚ K b) x) (Y (algebraMap ℚ K b) x y),
      φ a b hb hd (Point.some x y h) = Point.some _ _ h' := by
  have := elliptic a b hb hd
  have := target_elliptic a b hb hd
  let j := algebraMap ℚ K
  refine ⟨nonsingular_XY ((model a b).map j)
    ((model (-2 * a) (a ^ 2 - 4 * b)).map_target j) h.1 hx, ?_⟩
  unfold φ rationalQuotient
  rw [quotient_map]
  exact quotient_some _ _ h hx

theorem point_eq_T {x y : K} (h : ((curve a b)⁄K).toAffine.Nonsingular x y) (hx : x = 0) :
    Point.some x y h = T a b hb := by
  subst x
  have hy : y ^ 2 = 0 := by simpa using (equation a b 0 y).mp h.1
  exact (Point.some.injEq ..).mpr ⟨rfl, sq_eq_zero_iff.mp hy⟩

/-- The full geometric kernel consists of infinity and the chosen origin. -/
theorem φ_ker (P : Points (curve a b)) :
    φ a b hb hd P = 0 ↔ P = 0 ∨ P = T a b hb := by
  constructor
  · intro hP
    rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    by_cases hx : x = 0
    · exact Or.inr (point_eq_T a b hb h hx)
    obtain ⟨h', he⟩ := φ_some a b hb hd h hx
    exact False.elim (Point.some_ne_zero h' (he.symm.trans hP))
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact φ_T a b hb hd

/-- The explicit coordinate functions are rational, so the map commutes
with the full absolute Galois action. -/
theorem φ_act (σ : GQ) (P : Points (curve a b)) :
    φ a b hb hd (act (curve a b) σ P) = act (target a b) σ (φ a b hb hd P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Point.zero_def, map_zero]
  by_cases hx : x = 0
  · rw [point_eq_T a b hb h hx, act_T, φ_T, map_zero]
  obtain ⟨h', he⟩ := φ_some a b hb hd h hx
  rw [he]
  change φ a b hb hd (Point.map (W' := curve a b) σ.toAlgHom (Point.some x y h)) =
    Point.map (W' := target a b) σ.toAlgHom (Point.some _ _ h')
  rw [Point.map_some, Point.map_some]
  obtain ⟨_, he'⟩ := φ_some a b hb hd _ ((map_ne_zero_iff σ.toAlgHom σ.injective).mpr hx)
  rw [he', Point.some.injEq]
  simp only [X, Y, map_add, map_mul, map_sub, map_one, map_pow, map_div₀,
    AlgHom.commutes, and_self]

/-- All points above the new origin are killed by two. This rules out
backtracking along the dual edge for a lift of order four. -/
theorem φ_ne_T (P : Points (curve a b)) (hP : (2 : ℕ) • P ≠ 0) :
    φ a b hb hd P ≠ T (-2 * a) (a ^ 2 - 4 * b) hd := by
  intro he
  rcases P with _ | ⟨x, y, h⟩
  · exact hP (by rw [← Point.zero_def, two_smul, add_zero])
  by_cases hx : x = 0
  · rw [point_eq_T a b hb h hx, two_T] at hP
    exact hP rfl
  obtain ⟨_, hφ⟩ := φ_some a b hb hd h hx
  rw [hφ, T, Point.some.injEq] at he
  have hy : y = 0 := by
    apply sq_eq_zero_iff.mp
    rw [(equation a b x y).mp h.1]
    calc
      _ = x ^ 2 * X (algebraMap ℚ K a) (algebraMap ℚ K b) x := by
        unfold X
        field_simp
      _ = 0 := by rw [he.1, mul_zero]
  apply hP
  rw [two_smul]
  apply Point.add_self_of_Y_eq
  change y = -y - algebraMap ℚ K 0 * x - algebraMap ℚ K 0
  simp [hy]

#print axioms φ_surjective
#print axioms φ_some
#print axioms φ_ker
#print axioms φ_act
#print axioms φ_ne_T

end PrimeTwists.IsogenyTwo
