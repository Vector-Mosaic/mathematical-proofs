import SFRPart
import SFRFamily
import ECOneMap
import PrimeComponent

/-!
# Two twists from one nontorsion genus sum

The surviving projection supplies a rational point on one twist and
a point in the imaginary quadratic character space on the other.
Both points have infinite order. The same choice of genus sum provides
full inertia for the two layers attached to each point.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent Canonical Elliptic Elliptic.Specialize Varying
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- The first curve carries the rational centre and the second the
anti-invariant centre. -/
def RamifiedPair (E₁ E₀ : ShortCurve) (χ : GQ →* ℤˣ) : Prop :=
  ∃ R : E₁.model.toAffine.Point, addOrderOf R = 0 ∧
    RamifiedLayers E₁ (Tate.rational E₁.model R) χ ∧
    ∃ Z : Tate.Points E₀.model, addOrderOf Z = 0 ∧
      (∀ g : GQ, Tate.act E₀.model g Z = (χ g : ℤ) • Z) ∧ RamifiedLayers E₀ Z χ

/-- Descend the surviving component and transport it to the other twist. -/
theorem ramified_pair_of_part (Y : ClassPoint B D d) (h : D*d < 0)
    (hr : RamifiedRows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf (part Y) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    RamifiedPair (B.twist d hd) (B.twist D hD) (Y.qD.mul Y.qd).χ := by
  obtain ⟨R,hR,ho⟩ := Tate.twist_descent B hd Y.qd (part Y) (part_eigen Y h)
  let e := (Tate.twistEquiv B hD Y.qD).symm
  have hz : addOrderOf (e (part Y)) = 0 :=
    (addOrderOf_injective e.toAddMonoidHom e.injective (part Y)).trans hy
  refine ⟨R,ho.trans hy,?_,e (part Y),hz,part_twist_eigen Y h hD,ramified_layers_of_anti Y h hD hr⟩
  rw [← (Tate.twistEquiv B hd Y.qd).symm_apply_eq.mpr hR.symm]
  exact ramified_layers_of_part Y h hd hr

/-- Interchanging the factors leaves the imaginary quadratic character
unchanged and covers the other possible surviving projection. -/
theorem ramified_pair_of_rows (Y : ClassPoint B D d) (h : D*d < 0)
    (hr : RamifiedRows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    RamifiedPair (B.twist d hd) (B.twist D hD) (Y.qD.mul Y.qd).χ ∨
    RamifiedPair (B.twist D hD) (B.twist d hd) (Y.qD.mul Y.qd).χ := by
  rcases either_part Y h hy with hp | hp
  · exact .inl (ramified_pair_of_part Y h hr hp hD hd)
  have he : ((mirror Y).qD.mul (mirror Y).qd).χ = (Y.qD.mul Y.qd).χ := by
    rw [mirror_qD, mirror_qd, QuadraticAction.mul_χ, QuadraticAction.mul_χ, mul_comm]
  have hm : RamifiedRows B (mirror Y).point ((mirror Y).qD.mul (mirror Y).qd).χ := by
    rwa [he, mirror_point]
  right
  rw [← he]
  exact ramified_pair_of_part (mirror Y) (by rwa [mul_comm]) hm hp hd hD

/-- The two ramified systems from a single map and a single genus sum.
Neither the choice of rational twist nor any rank assertion is an input. -/
theorem ramified_pair (P : Parameter B (conductor B)) (S : Sheet B D d)
    (hy : addOrderOf (S.value P.system) = 0) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    ∃ κ : QuadraticAction (D*d), κ.χ cc = -1 ∧
      (RamifiedPair (B.twist d hd) (B.twist D hD) κ.χ ∨
       RamifiedPair (B.twist D hD) (B.twist d hd) κ.χ) := by
  have hx : Parametrizes B P P.system := fun _ _ _ _ => by rw [P.system_eq]
  have h : D*d < 0 := S.h.imag.trans (by decide)
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize P.system S R
  let Y := Z.toClass (artin_at P.specialize.cm.split)
  have he : S.value P.system = Y.point := (S.value_eq R P.system).trans Z.h
  have hr := ramified_sheet_rows P hx S (Y.qD.mul Y.qd)
  rw [he] at hr hy
  exact ⟨Y.qD.mul Y.qd,Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h,
    ramified_pair_of_rows Y h hr hy hD hd⟩

#print axioms ramified_pair_of_part
#print axioms ramified_pair_of_rows
#print axioms ramified_pair

end PrimeTwists.ShaProof
