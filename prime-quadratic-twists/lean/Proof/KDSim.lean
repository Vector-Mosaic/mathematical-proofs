import KDSimKernel

/-!
# Simultaneous two-primary division for a point and a quadratic twist

A rational point and a point transforming by an imaginary quadratic
character determine rational points on two curves. Over the quadratic
field their linear torsion kernels agree. Complex conjugation has
determinant −1 on each curve, so the simultaneous translation bound
applies. The twisting sign disappears after squaring the chosen element.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

/-- Over the quadratic field the twisting isomorphism identifies the two
linear kernels at every level. -/
private theorem common_linear (E : ShortCurve) {D : ℤ} (hd : (D : ℚ) ≠ 0)
    (qK : QuadraticAction D) (R : E.model.toAffine.Point)
    (P : (E.twist D hd).model.toAffine.Point) (j : ℕ) (σ : GQ) (hσ : qK.χ σ = 1) :
    (Tate.tower E.model R).action.linear j σ = 1 ↔
      (Tate.tower (E.twist D hd).model P).action.linear j σ = 1 := by
  rw [Kummer.DivisionTower.trivial_on_torsion, Kummer.DivisionTower.trivial_on_torsion]
  let W := (E.twist D hd).model
  let e := Tate.twistEquiv E hd qK
  have he (X : Tate.Points W) : e (Tate.act W σ X) = Tate.act E.model σ (e X) := by
    unfold e W
    rw [Tate.twistEquiv_act, hσ, Units.val_one, one_smul]
  change (∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 → Tate.act E.model σ X = X) ↔
    (∀ X : Tate.Points W, (2 ^ j : ℕ) • X = 0 → Tate.act W σ X = X)
  constructor
  · intro hf X hx
    apply e.injective
    rw [he, hf _ (by rw [← map_nsmul, hx, map_zero])]
  · intro hf X hx
    obtain ⟨Z,rfl⟩ := e.surjective X
    have hz : (2 ^ j : ℕ) • Z = 0 := e.injective (by rw [map_nsmul, hx, map_zero])
    rw [← he, hf _ hz]

/-- The translation indices over all torsion fields have one common
nonzero multiple for the given rational point. -/
private theorem index_multiple (E : ShortCurve) (R : E.model.toAffine.Point)
    (hR : addOrderOf R = 0) :
    ∃ b : ℕ, b ≠ 0 ∧ ∀ j, ((Tate.tower E.model R).action.translations j).index ∣ b := by
  obtain ⟨b,hb,h⟩ := Tate.division E R hR
  refine ⟨b,hb,fun j => ?_⟩
  rw [Tate.index_eq_degree_quotient]
  exact h j

/-- At every level a single element acts as complex conjugation on torsion.
Its square translates both division fibres by points of large order, with
one loss independent of the level and of the choices of division points. -/
theorem simultaneous (E : ShortCurve) (D : ℤ) (qK : QuadraticAction D) (hD : D < 0)
    (R : E.model.toAffine.Point) (hR : addOrderOf R = 0)
    (Y : Tate.Points E.model) (hY : addOrderOf Y = 0)
    (hact : ∀ g : GQ, Tate.act E.model g Y = (qK.χ g : ℤ) • Y) :
    ∃ C : ℕ, C ≠ 0 ∧ ∀ j : ℕ, ∃ g : GQ, qK.χ g = -1 ∧
      (∀ X : Tate.Points E.model, (2 ^ j : ℕ) • X = 0 →
        Tate.act E.model g X = Tate.act E.model cc X) ∧
      ∀ T U : Tate.Points E.model, (2 ^ j : ℕ) • T = Tate.rational E.model R →
        (2 ^ j : ℕ) • U = Y →
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (g * g) T - T)) ∧
        (2 ^ j ∣ C * addOrderOf (Tate.act E.model (g * g) U - U)) := by
  have hd : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne
  have hc : cc * cc = 1 := Tate.conjugation_squared Tate.embedding
  have hχ : qK.χ cc = -1 := Units.ext
    ((qK.at_conj_of_apply (Tate.conjugation_apply Tate.embedding)).trans
      (Int.sign_eq_neg_one_of_neg hD))
  obtain ⟨P,hP,ho⟩ := Tate.twist_descent E hd qK Y hact
  let W := E.twist D hd
  let L := Tate.tower E.model R
  let L' := Tate.tower W.model P
  obtain ⟨b,hb,hi⟩ := index_multiple E R hR
  obtain ⟨b',hb',hi'⟩ := index_multiple W P (ho.trans hY)
  refine ⟨4 * (b * b'), by positivity, fun j => ?_⟩
  have hiL : (L.action.translations j).index ∣ b * b' := dvd_mul_of_dvd_left (hi j) _
  have hiL' : (L'.action.translations j).index ∣ b * b' := dvd_mul_of_dvd_right (hi' j) _
  obtain ⟨σ,hσχ,hσ,hσ',hx,hy⟩ := Sim.simultaneous_delta L.action hc L'.action qK.χ
    (Tate.determinant E.model R Tate.embedding) (Tate.determinant W.model P Tate.embedding)
    hiL hiL' (common_linear E hd qK R P j)
  refine ⟨cc * σ, by rw [map_mul, hχ, hσχ, mul_one], ?_, ?_⟩
  · intro X hX
    have hf : Tate.act E.model σ X = X := (L.trivial_on_torsion σ j).mp hσ X hX
    rw [Tate.act_mul, hf]
  intro T U hT hU
  refine ⟨Sim.delta_order hc L hσ hx T hT, ?_⟩
  let e := Tate.twistEquiv E hd qK
  obtain ⟨Z,rfl⟩ := e.surjective U
  have hZ : (2 ^ j : ℕ) • Z = Tate.rational W.model P := by
    apply e.injective
    rw [map_nsmul, hU]
    exact hP.symm
  let g := cc * σ
  have he : Tate.act E.model (g * g) (e Z) - e Z =
      e (Tate.act W.model (g * g) Z - Z) := by
    rw [map_sub]
    unfold W e
    rw [Tate.twistEquiv_act, map_mul qK.χ, Int.units_mul_self, Units.val_one, one_smul]
  have heo (Q : Tate.Points W.model) : addOrderOf (e Q) = addOrderOf Q :=
    addOrderOf_injective e.toAddMonoidHom e.injective Q
  rw [he, heo]
  exact Sim.delta_order hc L' hσ' hy Z hZ

#print axioms simultaneous

end PrimeTwists.Descent
