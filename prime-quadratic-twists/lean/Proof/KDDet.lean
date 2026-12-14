import PrimeTwists.Tate
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange

/-!
# Determinant of the action of an equation stabilizer on torsion

Map the equation and its points along a field automorphism, then transport
along the equality of equations. The Weil pairing respects both operations.
Its multiplier is the cyclotomic exponent, which therefore gives the determinant.
-/

noncomputable section

open scoped Classical WeierstrassCurve
open TauCeti Isogeny WeierstrassCurve.Affine

namespace PrimeTwists.Descent

variable {W : WeierstrassCurve Tate.K} [W.IsElliptic] {g : GQ}

/-- The geometric torsion automorphism of a fixed equation. -/
def galTorsion (hg : W.map g.toRingHom = W) (q : ℕ) [Fact q.Prime] :
    AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) ≃ₗ[ZMod q]
      AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) :=
  let e := AddEquiv.ofBijective (W.torsionMapAlong g.toRingHom (q : ℤ))
    (W.torsionMapAlong_bijective g.toRingHom (by
      rw [Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr (NeZero.ne q)))
  let c := AddEquiv.cast (M := fun V : WeierstrassCurve Tate.K ↦ V.toAffine.Point) hg
  let f : AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) ≃+
      AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) := e.trans (c.torsionByCongr q)
  f.toLinearEquiv (fun a x ↦ by
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul])

theorem galTorsion_apply (hg : W.map g.toRingHom = W) (q : ℕ) [Fact q.Prime]
    (P : AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) :
    (galTorsion hg q P).val =
      (AddEquiv.cast (M := fun V : WeierstrassCurve Tate.K ↦ V.toAffine.Point) hg)
        (P.val.mapAlong g.toRingHom g.toRingHom.injective) := rfl

variable {q : ℕ} [Fact q.Prime] {a : ZMod q}

private theorem restrictRootsOfUnity_eq_smul
    (ha : ∀ z : Tate.K, z ^ q = 1 → g z = z ^ a.val) (z : Additive (rootsOfUnity q Tate.K)) :
    Additive.ofMul (restrictRootsOfUnity g.toRingHom q z.toMul) = a • z := by
  rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  apply Subtype.val_injective
  apply Units.val_injective
  rw [toMul_ofMul, restrictRootsOfUnity_coe_apply, toMul_nsmul]
  have hz := congrArg Units.val ((mem_rootsOfUnity q _).mp z.toMul.property)
  simpa using ha (z.toMul.val.val) (by simpa using hz)

/-- The determinant is exactly the exponent on the roots of unity, by functoriality
and nondegeneracy of the Weil pairing. -/
theorem det_galTorsion (hg : W.map g.toRingHom = W)
    (ha : ∀ z : Tate.K, z ^ q = 1 → g z = z ^ a.val) :
    LinearMap.det (galTorsion hg q).toLinearMap = a := by
  have hq : (q : Tate.K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  apply det_eq_of_weilPairing_eq_smul (W := W.toAffine) hq
  intro P Q
  exact (WeierstrassCurve.weilPairing_torsionByCongr_cast hg q hq
    (W.torsionMapAlong g.toRingHom q P) (W.torsionMapAlong g.toRingHom q Q)).trans
    ((W.weilPairing_torsionMapAlong g.toRingHom q hq P Q).trans
      (restrictRootsOfUnity_eq_smul ha _))

theorem det_galTorsion_nonsquare (hg : W.map g.toRingHom = W) (hns : ¬ IsSquare a)
    (ha : ∀ z : Tate.K, z ^ q = 1 → g z = z ^ a.val) :
    ¬ IsSquare (LinearMap.det (galTorsion hg q).toLinearMap) := by
  rwa [det_galTorsion hg ha]

section Subgroup

variable (H : Subgroup GQ) (hW : ∀ g : H, W.map g.val.toRingHom = W)
  (q : ℕ) [Fact q.Prime]

/-- The torsion representation on a subgroup fixing the equation. -/
def galTorsionHom : H →* (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ) ≃ₗ[ZMod q]
    AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) where
  toFun g := galTorsion (hW g) q
  map_one' := by
    apply LinearEquiv.ext
    intro P
    apply Subtype.ext
    change (galTorsion (hW 1) q P).val = P.val
    rw [galTorsion_apply, AddEquiv.cast_apply]
    rcases P.val with _ | ⟨x, y, h⟩
    · rw [← Point.zero_def, Point.mapAlong_zero, Point.cast_zero (hW 1)]
    · rw [Point.mapAlong_some, Point.cast_some (hW 1)]
      rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro P
    apply Subtype.ext
    rw [mul_apply_eq_comp, galTorsion_apply, galTorsion_apply, galTorsion_apply]
    simp only [AddEquiv.cast_apply]
    rcases P.val with _ | ⟨x, y, hxy⟩
    · rw [← Point.zero_def, Point.mapAlong_zero, Point.cast_zero (hW (g * h)),
        Point.mapAlong_zero, Point.cast_zero (hW h), Point.mapAlong_zero, Point.cast_zero (hW g)]
    · rw [Point.mapAlong_some, Point.cast_some (hW (g * h)), Point.mapAlong_some,
        Point.cast_some (hW h), Point.mapAlong_some, Point.cast_some (hW g)]
      rfl

theorem galTorsionHom_apply (g : H) :
    galTorsionHom H hW q g = galTorsion (hW g) q := rfl

/-- Each point has algebraic coordinates and the torsion is finite. -/
theorem galTorsionHom_locallyConstant : IsLocallyConstant (galTorsionHom H hW q) := by
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) :=
    W.finite_torsionBy (Int.natCast_ne_zero.mpr (NeZero.ne q))
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_
  suffices h : ∀ᶠ t in nhds g, ∀ P, galTorsionHom H hW q t P = galTorsionHom H hW q g P by
    exact h.mono fun t ht ↦ LinearEquiv.ext ht
  rw [Filter.eventually_all]
  intro P
  have hcoord (x : Tate.K) : ∀ᶠ t in nhds g, t.val x = g.val x :=
    (IsLocallyConstant.iff_eventually_eq _).1
      (((Algebra.IsIntegral.isIntegral (R := ℚ) x).isLocallyConstant_apply).comp_continuous
        (continuous_subtype_val (p := fun t : GQ ↦ t ∈ H))) g
  simp only [galTorsionHom_apply, Subtype.ext_iff, galTorsion_apply, AddEquiv.cast_apply]
  rcases P.val with _ | ⟨x, y, hxy⟩
  · filter_upwards with t
    rw [← Point.zero_def, Point.mapAlong_zero, Point.cast_zero (hW t),
      Point.mapAlong_zero, Point.cast_zero (hW g)]
  · filter_upwards [hcoord x, hcoord y] with t hx hy
    rw [Point.mapAlong_some, Point.cast_some (hW t), Point.mapAlong_some, Point.cast_some (hW g),
      Point.some.injEq]
    exact ⟨hx, hy⟩

end Subgroup

#print axioms det_galTorsion
#print axioms det_galTorsion_nonsquare
#print axioms galTorsionHom_locallyConstant

end PrimeTwists.Descent
