import XCycles

/-!
# Scalar extension of the graph at 103

The defining equations and the quotient steps descend along the
prime-field embedding. On the target, the same embedding sends the
graph value to the value of the marked point.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable (K : Type) [Field K] [Algebra R K]

def vertex (v : Vertex) : K × K :=
  (algebraMap R K v.1, algebraMap R K v.2)

theorem vertex_injective : Function.Injective (vertex K) := by
  intro u v h
  exact Prod.ext ((algebraMap R K).injective (congrArg Prod.fst h))
    ((algebraMap R K).injective (congrArg Prod.snd h))

theorem valid_lift {v : Vertex} (h : valid (vertex K v).1 (vertex K v).2) :
    valid v.1 v.2 := by
  simp only [valid, vertex] at h
  obtain ⟨ha, ha', hb, hb', hab, he⟩ := h
  refine ⟨fun e => ha (by rw [e, map_zero]), fun e => ha' (by rw [e, map_one]),
    fun e => hb (by rw [e, map_zero]), fun e => hb' (by rw [e, map_one]),
    fun e => hab (by rw [e]), (algebraMap R K).injective ?_⟩
  simpa only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, map_ofNat] using he

theorem vertex_step (v : Vertex) (e : R) :
    vertex K (stepPair v e) = stepPair (vertex K v) (algebraMap R K e) := by
  simp only [vertex, stepPair, stepCoord, veluX, cfA, cfB, c4, map_add, map_mul, map_sub,
    map_pow, map_div₀, map_zero, map_one, map_ofNat]

theorem edge_lift {x y : Vertex} (e : R)
    (he : poly (vertex K x).1 (vertex K x).2 (algebraMap R K e) = 0)
    (hy : stepPair (vertex K x) (algebraMap R K e) = vertex K y) : edge x y := by
  refine ⟨e, (algebraMap R K).injective ?_, vertex_injective K ((vertex_step K x e).trans hy)⟩
  simpa only [vertex, poly, cfA, cfB, c4, map_add, map_sub, map_mul, map_pow, map_div₀,
    map_zero, map_one, map_ofNat] using he

theorem base_map : (base R).map (algebraMap R K) = base K := by
  simp only [base, WeierstrassCurve.map, map_zero, map_neg, map_ofNat]

variable [DecidableEq K]

def mapDot : (base R).toAffine.Point →+ (base K).toAffine.Point :=
  (AddEquiv.cast (M := fun W : WeierstrassCurve K => W.toAffine.Point) (base_map K)).toAddMonoidHom.comp
    (AddMonoidHom.mk' (Point.mapAlong _ (algebraMap R K).injective)
      (Point.mapAlong_add _ (algebraMap R K).injective))

theorem mapDot_injective : Function.Injective (mapDot K) :=
  (AddEquiv.cast (M := fun W : WeierstrassCurve K => W.toAffine.Point) (base_map K)).injective.comp
    (Point.mapAlong_injective _ (algebraMap R K).injective)

theorem mapDot_paint (a b : R) :
    mapDot K (paint a b) = paint (algebraMap R K a) (algebraMap R K b) := by
  have hn : (base K).toAffine.Nonsingular
      (x11 (algebraMap R K a) (algebraMap R K b)) (y11 (algebraMap R K a) (algebraMap R K b)) ↔
      (base R).toAffine.Nonsingular (x11 a b) (y11 a b) := by
    have h := map_nonsingular (base R).toAffine (algebraMap R K).injective (x11 a b) (y11 a b)
    rw [show (base R).toAffine.map (algebraMap R K) = (base K).toAffine from base_map K] at h
    simpa only [x11, y11, map_add, map_mul, map_sub, map_pow, map_div₀, map_one, map_ofNat] using h
  by_cases h : (base R).toAffine.Nonsingular (x11 a b) (y11 a b)
  · rw [paint, paint, dite_eq_left h, dite_eq_left (hn.mpr h), mapDot, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply, Point.mapAlong_some, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.cast_apply, Point.cast_some (base_map K), Point.some.injEq]
    simp only [x11, y11, map_add, map_mul, map_sub, map_pow, map_div₀, map_one, map_ofNat,
      and_self]
  · rw [paint, paint, dite_eq_right h, dite_eq_right (mt hn.mp h), map_zero]

theorem mapDot_out {W : WeierstrassCurve K} {T : W.toAffine.Point} {v : Vertex}
    (hm : mark T = vertex K v) : mapDot K (dot v) = out T := by
  rw [dot, map_nsmul, mapDot_paint, out]
  rw [show gap T 3 = algebraMap R K v.1 from congrArg Prod.fst hm,
      show gap T 4 = algebraMap R K v.2 from congrArg Prod.snd hm]

#print axioms valid_lift
#print axioms edge_lift
#print axioms mapDot_injective
#print axioms mapDot_out

end PrimeTwists.Marked11
