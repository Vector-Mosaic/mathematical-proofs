import KDGoodGalBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# Open stabilizers of isogenies over the algebraic closure of ℚ

Two morphisms of degree d differ by a morphism of degree at most 4d, by
the quadratic degree form. They coincide once they agree on n-torsion
for n > 4d. Fixing these finitely many points and their images therefore
gives equivariance on all geometric points. Finite sets of such conditions
are simultaneously realized on an open normal subgroup.
-/

noncomputable section

open scoped Classical WeierstrassCurve Topology
open TauCeti Isogeny WeierstrassCurve.Affine Filter

namespace PrimeTwists.Descent

variable {W V : WeierstrassCurve Tate.K} {g : GQ}

/-- The point action when the automorphism fixes the coefficients. -/
def galPoint (hW : W.map g.toRingHom = W) (P : W.toAffine.Point) : W.toAffine.Point :=
  (AddEquiv.cast (M := fun X : WeierstrassCurve Tate.K ↦ X.toAffine.Point) hW)
    (P.mapAlong g.toRingHom g.toRingHom.injective)

/-- All coordinates of a fixed algebraic point are fixed near the identity. -/
theorem near_fix_point (P : W.toAffine.Point) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ hW : W.map g.toRingHom = W, galPoint hW P = P := by
  have fix (x : Tate.K) : ∀ᶠ g : GQ in 𝓝 1, g x = x :=
    (IsLocallyConstant.iff_eventually_eq _).mp
      ((Algebra.IsIntegral.isIntegral (R := ℚ) x).isLocallyConstant_apply) 1
  rcases P with _ | ⟨x, y, h⟩
  · filter_upwards with g hW
    rw [galPoint, ← Point.zero_def, Point.mapAlong_zero, map_zero]
  · filter_upwards [fix x, fix y] with g hx hy hW
    rw [galPoint, Point.mapAlong_some, AddEquiv.cast_apply, Point.cast_some hW, Point.some.injEq]
    exact ⟨hx, hy⟩

/-- Shrink a neighbourhood of one to an open normal subgroup. -/
theorem exists_normal_near_one {P : GQ → Prop} (h : ∀ᶠ g : GQ in 𝓝 1, P g) :
    ∃ H : Subgroup GQ, H.Normal ∧ IsOpen (H : Set GQ) ∧ ∀ g : H, P g.val := by
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen', fun g ↦ hU (hN g.property)⟩

/-- Finitely many requirements near the identity hold on one open normal subgroup. -/
theorem exists_normal_near_one_all {ι : Type*} [Finite ι] {P : ι → GQ → Prop}
    (h : ∀ i, ∀ᶠ g : GQ in 𝓝 1, P i g) :
    ∃ H : Subgroup GQ, H.Normal ∧ IsOpen (H : Set GQ) ∧ ∀ g : H, ∀ i, P i g.val :=
  exists_normal_near_one (eventually_all.mpr h)

/-- Open normal stabilizer of an equation and a geometric point. -/
theorem exists_normal_point (P : W.toAffine.Point) :
    ∃ H : Subgroup GQ, H.Normal ∧ IsOpen (H : Set GQ) ∧
      ∃ hW : ∀ g : H, W.map g.val.toRingHom = W, ∀ g : H, galPoint (hW g) P = P := by
  obtain ⟨H, hN, ho, h⟩ := exists_normal_near_one ((near_fix_curve W).and (near_fix_point P))
  exact ⟨H, hN, ho, fun g ↦ (h g).1, fun g ↦ (h g).2 (h g).1⟩

variable [W.IsElliptic] [V.IsElliptic]

theorem galTorsion_eq_galPoint (hW : W.map g.toRingHom = W) (q : ℕ) [Fact q.Prime]
    (P : AddSubgroup.torsionBy W.toAffine.Point (q : ℤ)) :
    (galTorsion hW q P).val = galPoint hW P.val := rfl

private theorem eq_of_agree_on_torsion (f t : Hom W.toAffine V.toAffine)
    (hd : t.degree = f.degree) (n : ℕ) (hn : 4 * f.degree < n)
    (h : ∀ P : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ),
      t.pointMap P.val = f.pointMap P.val) : t = f := by
  have hdeg : (t - f).degree ≤ 4 * f.degree := by
    have he := Hom.polar_degree_add_right t f (-f)
    simp only [QuadraticMap.polar, add_neg_cancel, add_zero, Hom.degree_zero, Hom.degree_neg,
      ← sub_eq_add_neg] at he
    omega
  rcases Hom.eq_zero_or_exists_ofIsogeny (t - f) with he | ⟨e, he⟩
  · exact sub_eq_zero.mp he
  have hker (P : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) : P.val ∈ e.toPointHom.ker := by
    rw [AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← he, Hom.sub_pointMap,
      h P, sub_self]
  let ι : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) → e.toPointHom.ker :=
    fun P ↦ ⟨P.val, hker P⟩
  have := e.finite_ker_toPointHom
  have hc := Nat.card_le_card_of_injective ι
    (fun _ _ hP ↦ Subtype.ext (congrArg (fun z : e.toPointHom.ker ↦ z.val) hP))
  rw [W.natCard_torsionBy (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr (by omega)),
    Int.natAbs_natCast, e.card_ker_toPointHom_eq_degree] at hc
  rw [he, Hom.degree_ofIsogeny] at hdeg
  have hle : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem cast_hom {W' V' : WeierstrassCurve Tate.K} [W'.IsElliptic] [V'.IsElliptic]
    (hW : W' = W) (hV : V' = V) (f : Hom W'.toAffine V'.toAffine) :
    ∃ t : Hom W.toAffine V.toAffine, t.degree = f.degree ∧ ∀ P : W'.toAffine.Point,
      t.pointMap ((AddEquiv.cast (M := fun X : WeierstrassCurve Tate.K ↦ X.toAffine.Point) hW) P) =
        (AddEquiv.cast (M := fun X : WeierstrassCurve Tate.K ↦ X.toAffine.Point) hV)
          (f.pointMap P) := by
  subst W' V'
  exact ⟨f, rfl, fun _ ↦ rfl⟩

/-- A fixed morphism commutes with Galois action near the identity. -/
theorem near_one_hom (f : Hom W.toAffine V.toAffine) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ (hW : W.map g.toRingHom = W) (hV : V.map g.toRingHom = V)
      (P : W.toAffine.Point), galPoint hV (f.pointMap P) = f.pointMap (galPoint hW P) := by
  let n := 4 * f.degree + 1
  have : Finite (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) :=
    W.finite_torsionBy (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hfix : ∀ᶠ g : GQ in 𝓝 1, ∀ P : AddSubgroup.torsionBy W.toAffine.Point (n : ℤ),
      (∀ hW : W.map g.toRingHom = W, galPoint hW P.val = P.val) ∧
      (∀ hV : V.map g.toRingHom = V, galPoint hV (f.pointMap P.val) = f.pointMap P.val) :=
    eventually_all.mpr fun P ↦ (near_fix_point P.val).and (near_fix_point (f.pointMap P.val))
  filter_upwards [hfix] with g hg hW hV P
  obtain ⟨t, hd, ht⟩ := cast_hom hW hV (f.map g.toRingHom)
  rw [Hom.degree_map] at hd
  have comm (Q : W.toAffine.Point) :
      t.pointMap (galPoint hW Q) = galPoint hV (f.pointMap Q) := by
    rw [galPoint, ht, Hom.pointMap_map]
    rfl
  have he : t = f := by
    refine eq_of_agree_on_torsion f t hd n (Nat.lt_succ_self _) fun Q ↦ ?_
    have h := comm Q.val
    rwa [(hg Q).1 hW, (hg Q).2 hV] at h
  exact (comm P).symm.trans (congrArg (fun u ↦ Hom.pointMap u (galPoint hW P)) he)

/-- Every isogeny commutes on all geometric points with Galois elements near one. -/
theorem near_one_isogeny (φ : Isogeny W.toAffine V.toAffine) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ (hW : W.map g.toRingHom = W) (hV : V.map g.toRingHom = V)
      (P : W.toAffine.Point), galPoint hV (φ.toPointHom P) = φ.toPointHom (galPoint hW P) := by
  simpa only [Hom.pointMap_ofIsogeny_eq_toPointHom] using near_one_hom (Hom.ofIsogeny φ)

/-- A degree-one isogeny lets us test triviality on torsion using either model. -/
theorem near_one_iso (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) :
    ∀ᶠ g : GQ in 𝓝 1, ∀ (hW : W.map g.toRingHom = W) (hV : V.map g.toRingHom = V)
      (q : ℕ) [Fact q.Prime], galTorsion hV q = 1 → galTorsion hW q = 1 := by
  have hinj : Function.Injective e.toPointHom :=
    e.toPointHom.ker_eq_bot_iff.mp (AddSubgroup.card_eq_one.mp
      (e.card_ker_toPointHom_eq_degree.trans he))
  filter_upwards [near_one_isogeny e] with g hg hW hV q hq hVq
  apply LinearEquiv.ext
  intro P
  apply Subtype.ext
  apply hinj
  let Q : AddSubgroup.torsionBy V.toAffine.Point (q : ℤ) :=
    ⟨e.toPointHom P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
  have h := galTorsion_eq_galPoint hV q Q
  rw [hVq] at h
  rw [galTorsion_eq_galPoint, ← hg hW hV]
  exact h.symm

/-- Open normal stabilizer of both equations and the isogeny on all points. -/
theorem exists_normal_isogeny (φ : Isogeny W.toAffine V.toAffine) :
    ∃ H : Subgroup GQ, H.Normal ∧ IsOpen (H : Set GQ) ∧
      ∃ (hW : ∀ g : H, W.map g.val.toRingHom = W) (hV : ∀ g : H, V.map g.val.toRingHom = V),
        ∀ (g : H) (P : W.toAffine.Point),
          galPoint (hV g) (φ.toPointHom P) = φ.toPointHom (galPoint (hW g) P) := by
  obtain ⟨H, hN, ho, h⟩ := exists_normal_near_one
    ((near_fix_curve W).and ((near_fix_curve V).and (near_one_isogeny φ)))
  exact ⟨H, hN, ho, fun g ↦ (h g).1, fun g ↦ (h g).2.1,
    fun g ↦ (h g).2.2 (h g).1 (h g).2.1⟩

#print axioms exists_normal_near_one_all
#print axioms near_one_isogeny
#print axioms near_one_iso
#print axioms exists_normal_point
#print axioms exists_normal_isogeny

end PrimeTwists.Descent
