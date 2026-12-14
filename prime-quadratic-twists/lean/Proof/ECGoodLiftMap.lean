import ECGoodLift
import ECChangeCoords
import ECChangeIntegral
import ECAway

/-!
# Lifting an isomorphism with its action on prime-to-p torsion

For an integral coordinate change, the two affine coordinate identities
survive reduction at points that remain affine. Prime-to-p torsion has
this property away from the origin on both sides of an isomorphism.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

private theorem changed_iff_map {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (C : VariableChange K) (h : C • W = V)
    (P : W.toAffine.Point) (hP : P ≠ 0) (Q : V.toAffine.Point) (hQ : Q ≠ 0) :
    Changed C P Q ↔ (Hom.ofIsogeny (variableChangeIsogeny C h)).pointMap P = Q := by
  have hs : Sep (variableChangeIsogeny C h) := by
    apply (inseparableDegree_eq_one_iff_isSeparable _).mp
    have hd := (variableChangeIsogeny C h).separableDegree_mul_inseparableDegree
    rw [degree_variableChangeIsogeny, mul_eq_one] at hd
    exact hd.2
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom, changed_iff C h P hP Q hQ]

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

private theorem change_on_away {M N : Good s} (D : VariableChange s.v.valuationSubring)
    (hw : D.map (algebraMap s.v.valuationSubring Tate.K) • M.W = N.W)
    (hb : D.map (residue _) • M.bar = N.bar) (P : M.up) (ha : Away p P) :
    N.red ((Hom.ofIsogeny (variableChangeIsogeny _ hw)).pointMap P) =
      (Hom.ofIsogeny (variableChangeIsogeny _ hb)).pointMap (M.red P) := by
  by_cases hP : P = 0
  · rw [hP, Hom.pointMap_zero, map_zero, map_zero, Hom.pointMap_zero]
  let ψ := variableChangeIsogeny _ hw
  let Q := (Hom.ofIsogeny ψ).pointMap P
  have hQ : Q ≠ 0 := by
    intro hz
    have hd := pointMap_dual_pointMap ψ P
    unfold Q at hz
    rw [hz, Hom.pointMap_zero, show ψ.degree = 1 from degree_variableChangeIsogeny _ _,
      one_smul] at hd
    exact hP hd.symm
  have haq : Away p Q := ha.map (Hom.ofIsogeny ψ).pointMapHom
  have hm : M.red P ≠ 0 := fun hz => hP (reduce_zero s (W := M.W) ha hz)
  have hn : N.red Q ≠ 0 := fun hz => hQ (reduce_zero s (W := N.W) haq hz)
  apply Eq.symm
  apply (changed_iff_map _ hb _ hm _ hn).mp
  have hc := (changed_iff_map _ hw P hP Q hQ).mpr rfl
  obtain ⟨X,Y,hX,hY,kX,kY⟩ := reduce_coords s (W := M.W) P hm
  obtain ⟨x,y,hx,hy,kx,ky⟩ := reduce_coords s (W := N.W) Q hn
  have hz := change_residue s _ D rfl x y X Y (by rw [hX,hY,hx,hy]; exact hc)
  dsimp only at hz
  rw [kx, ky, kX, kY] at hz
  exact hz

/-- A specified degree-one map out of the special fibre lifts to a
degree-one map whose action on prime-to-p torsion reduces to that map. -/
theorem lift_iso (M : Good s) (V : WeierstrassCurve s.field) [V.IsElliptic]
    (φ : Isogeny M.bar.toAffine V.toAffine) (hd : φ.degree = 1) :
    ∃ (N : Good s) (ψ : M.Iso N) (he : N.bar = V), ψ.degree = 1 ∧
      ∀ P : M.up, Away p P →
        (AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) he)
          (N.red ((Hom.ofIsogeny ψ).pointMap P)) = (Hom.ofIsogeny φ).pointMap (M.red P) := by
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one φ hd
  obtain ⟨N, D, hD, hw, hb⟩ := lift_coordinates M C
  have he : N.bar = V := hb.symm.trans hC
  refine ⟨N, variableChangeIsogeny _ hw, he, degree_variableChangeIsogeny _ _, ?_⟩
  cases he
  subst C
  exact change_on_away D hw hb

#print axioms lift_iso

end PrimeTwists.Elliptic.Specialize
