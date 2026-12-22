import ObstructionRepresentative
import DescentHypercube
import LocalLiftRealBound

/-!
# All Selmer cocycles split in the effective hypercube group

At each completion take the local point and a geometric half from the
definition of the Selmer condition. A generic translate modulo doubling
provides a point-section representative. Its transporter has precisely the
pushed-forward cocycle, by the explicit calculation over the algebraic closure.
-/

noncomputable section
open scoped Classical
open WeierstrassCurve.Affine
open TwoMarked.Orbit (weier B0 CQ transform factor Mat)
open TwoMarked.Selmer TwoMarked.Selmer.Descent
namespace TwoMarked.Obstruction

variable {F : Type} [Field F]

theorem normalize_rep {a b r s : F} {P : (weier a b r s).toAffine.Point}
    (hp : ¬ TwoMarked.LocalLift.IsDouble P)
    {x y : F} {H : (weier a b r s).toAffine.Nonsingular x y}
    {Q : (weier a b r s).toAffine.Point} (he : P+(Q+Q) = Point.some x y H)
    (hy : y ≠ 0) (hx : (x-r)*(x-s)*(x-(-r-s)) ≠ 0) :
    ∃ B, TwoMarked.LocalLift.Represents P B := by
  let d : Fin 4 → Orbit.Small F := ![!![(-y)⁻¹,0;0,1],1,1,1]
  refine ⟨transform d (CQ a r s x y),Or.inr ⟨hp,x,y,H,Q,he,hy,hx,d,?_,rfl⟩⟩
  simp [d,Orbit.factor,Matrix.det_fin_two,hy]

variable (x : Label)

theorem real_rep (hd : (model x).Δ ≠ 0) (P : (equation x ℝ).toAffine.Point) :
    ∃ B, TwoMarked.LocalLift.Represents P B := by
  have : (TwoMarked.LocalLift.E (x.1 : ℝ) x.2.1 x.2.2.1 x.2.2.2).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (delta ℝ hd)⟩
  by_cases hp : TwoMarked.LocalLift.IsDouble P
  · exact ⟨_,Or.inl ⟨hp,rfl⟩⟩
  obtain ⟨_,_,_,_,he,hy,hx⟩ := TwoMarked.LocalLift.RealPlace.generic_real P hp
  exact normalize_rep hp he hy hx

theorem padic_rep (p : ℕ) [Fact p.Prime] (P : (equation x ℚ_[p]).toAffine.Point) :
    ∃ B, TwoMarked.LocalLift.Represents P B := by
  by_cases hp : TwoMarked.LocalLift.IsDouble P
  · exact ⟨_,Or.inl ⟨hp,rfl⟩⟩
  obtain ⟨_,_,_,_,he,hy,hx⟩ := TwoMarked.LocalLift.marked_coset
    (Padic.norm_int_le_one x.1) (Padic.norm_int_le_one x.2.1)
    (Padic.norm_int_le_one x.2.2.1) (Padic.norm_int_le_one x.2.2.2) P
  exact normalize_rep hp he hy hx

def labelExt (F : Type) [Field F] :
    Extension (x.1 : F) x.2.1 x.2.2.1 x.2.2.2 (x.1 : AlgebraicClosure F) x.2.1 x.2.2.1 x.2.2.2 where
  fa := map_intCast _ _
  fb := map_intCast _ _
  fr := map_intCast _ _
  fs := map_intCast _ _
  send := move x (algebraMap F (AlgebraicClosure F))
  send_some := move_some (x := x) (algebraMap F (AlgebraicClosure F))
  act σ := move x σ.toRingEquiv.toRingHom
  act_some σ := move_some (x := x) σ.toRingEquiv.toRingHom

variable {x}

theorem split_place (F : Type) [Field F] [CharZero F] (hd : (model x).Δ ≠ 0)
    (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) (hv : LocallyTrivial x F)
    (hrp : ∀ P : (equation x F).toAffine.Point, ∃ B, TwoMarked.LocalLift.Represents P B)
    (z : everywhere x) :
    LocalTrivial (fun σ => (stabilizer x hd hr).i (cocycleValue z σ)) F := by
  obtain ⟨P,Q,hQ,hz⟩ := local_half F z hv
  obtain ⟨B,hB⟩ := hrp (coords x F P)
  let e := labelExt x F
  have hu : coords x (AlgebraicClosure F) Q + coords x (AlgebraicClosure F) Q =
      e.send (coords x F P) := by
    rw [← map_add,hQ]
    exact (coords_geo P).symm
  obtain ⟨g,_,hg⟩ := e.rep (delta F hd) (separate F hr) hB hu
  refine ⟨g,fun τ => ?_⟩
  rw [stabilizer_push,hg]
  apply inclusion_congr
  change coords x (AlgebraicClosure F) (push F x (z.val (restrict F τ))) = _
  rw [hz τ,map_sub,← coords_localAct]
  rfl

theorem localCondition (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0) :
    (stabilizer x hd hr).localCondition := by
  intro z
  exact ⟨split_place ℝ hd hr (real x) (real_rep x hd) z,
    fun p _ => split_place ℚ_[p] hd hr (padic x p) (padic_rep x p) z⟩

end TwoMarked.Obstruction

#print axioms TwoMarked.Obstruction.localCondition
