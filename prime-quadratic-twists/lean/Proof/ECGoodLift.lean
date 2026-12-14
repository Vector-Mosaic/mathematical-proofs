import ECGoodModel

/-!
# Lifting a smooth equation and its changes of variables

The lifted coefficients define a smooth model since the discriminant is
already nonzero in the residue field. A lift of the scale of a coordinate
change is a unit for the same reason.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve IsLocalRing
open scoped WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

/-- The integral equation recovered from the generic fibre is the original
one, by injectivity of the inclusion of the valuation ring. -/
private theorem good_of_equation (s : Fibre B p) (L : WeierstrassCurve s.v.valuationSubring)
    [L.IsElliptic] :
    ∃ M : Good s, M.W = L.map (algebraMap s.v.valuationSubring Tate.K) ∧
      M.bar = L.map (residue _) := by
  have hi : WeierstrassCurve.IsIntegral s.v.valuationSubring (L⁄Tate.K) := ⟨⟨L, rfl⟩⟩
  have he : integralModel s.v.valuationSubring (L⁄Tate.K) = L :=
    WeierstrassCurve.map_injective (IsFractionRing.injective s.v.valuationSubring Tate.K)
      (baseChange_integralModel_eq _ _)
  have hs : (integralModel s.v.valuationSubring (L⁄Tate.K)).IsElliptic := by
    rw [he]
    infer_instance
  exact ⟨{ W := L⁄Tate.K }, rfl, congrArg (fun A => A.map (residue _)) he⟩

/-- Every elliptic equation over the residue field lifts to a good model. -/
theorem lift_equation (s : Fibre B p) (W : WeierstrassCurve s.field) [W.IsElliptic] :
    ∃ M : Good s, M.bar = W := by
  obtain ⟨a₁,h₁⟩ := residue_surjective W.a₁
  obtain ⟨a₂,h₂⟩ := residue_surjective W.a₂
  obtain ⟨a₃,h₃⟩ := residue_surjective W.a₃
  obtain ⟨a₄,h₄⟩ := residue_surjective W.a₄
  obtain ⟨a₆,h₆⟩ := residue_surjective W.a₆
  let L : WeierstrassCurve s.v.valuationSubring := ⟨a₁,a₂,a₃,a₄,a₆⟩
  have hL : L.map (residue _) = W := WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆
  have hs : L.IsElliptic := by
    rw [isElliptic_iff, ← residue_ne_zero_iff_isUnit, ← map_Δ, hL]
    exact W.isUnit_Δ.ne_zero
  obtain ⟨M, _, hm⟩ := good_of_equation s L
  exact ⟨M, hm.trans hL⟩

/-- Lift the coordinate change over the valuation ring and apply it to the
given model. Both its generic and special fibres have the prescribed form. -/
theorem lift_coordinates {s : Fibre B p} (M : Good s) (C : VariableChange s.field) :
    ∃ (N : Good s) (D : VariableChange s.v.valuationSubring),
      D.map (residue _) = C ∧ D.map (algebraMap s.v.valuationSubring Tate.K) • M.W = N.W ∧
      C • M.bar = N.bar := by
  obtain ⟨u,hu⟩ := residue_surjective (C.u : s.field)
  obtain ⟨r,hr⟩ := residue_surjective C.r
  obtain ⟨z,hz⟩ := residue_surjective C.s
  obtain ⟨t,ht⟩ := residue_surjective C.t
  have hu' : IsUnit u := (residue_ne_zero_iff_isUnit _).mp (hu ▸ C.u.ne_zero)
  let D : VariableChange s.v.valuationSubring := ⟨hu'.unit, r, z, t⟩
  have hD : D.map (residue _) = C := VariableChange.ext (Units.ext hu) hr hz ht
  obtain ⟨N, hW, hb⟩ := good_of_equation s (D • integralModel s.v.valuationSubring M.W)
  refine ⟨N, D, hD, ?_, ?_⟩
  · rw [hW, ← map_variableChange, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq]
  · rw [hb, ← map_variableChange, hD]

#print axioms lift_equation
#print axioms lift_coordinates

end PrimeTwists.Elliptic.Specialize
