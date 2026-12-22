import DescentCover

/-! # A rational point on the first cover

At the global field a point on the cover need not exist. It exists
exactly for Selmer classes coming from a rational point.
-/
noncomputable section
open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace TwoMarked.Selmer.Descent
variable {x : Label}

theorem rationalImage_geo (P : Rational x) :
    rationalImage x P = geo ℚ x P := by
  apply (globalPoint x).injective
  rw [rationalImage,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  rcases P with _|⟨a,b,h⟩
  · rfl
  erw [basePointCoeff_some,geo,Point.map_some]
  apply congrArg ((curve x).pointCoeffEquiv)
  erw [Point.some.injEq]
  exact ⟨(sep.symm.commutes a).symm,(sep.symm.commutes b).symm⟩
  all_goals exact (((model x).toAffine.baseChange_nonsingular
    (Algebra.ofId ℚ K).injective a b).mpr h)

theorem rational_iff_kummer (hd : (model x).Δ ≠ 0) (z : everywhere x) :
    (∃ Q, ∀ σ : G, z.val σ = act x σ Q - Q) ↔
      ∃ P : Rational x, kummer hd (mk2 P) = QuotientAddGroup.mk z := by
  constructor
  · rintro ⟨Q,hQ⟩
    have hf (σ : G) : act x σ (Q+Q) = Q+Q := by
      rw [← sub_eq_zero,map_add,← sub_add_sub_comm,← hQ,(isCocycle z).2.1]
    obtain ⟨P,hP⟩ := fixed_geo ℚ (Q+Q) hf
    have hh : Q+Q = rationalImage x P := hP.symm.trans (rationalImage_geo (x := x) P).symm
    refine ⟨P,?_⟩
    rw [kummer_mk hd hh]
    exact congrArg (QuotientAddGroup.mk) (Subtype.ext (funext hQ).symm)
  · rintro ⟨P,hP⟩
    obtain ⟨Q,hQ⟩ := hasHalf hd P
    rw [kummer_mk hd hQ,same_class_iff] at hP
    obtain ⟨T,_,hT⟩ := hP
    refine ⟨Q+T,fun σ => ?_⟩
    have he : z.val σ - (act x σ Q - Q) = act x σ T - T := hT _
    rw [map_add,← sub_add_sub_comm,add_comm,← sub_eq_iff_eq_add]
    exact he

theorem soluble_iff_kummer (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    {B : Orbit.Mat ℚ} {z : everywhere x} (h : (stabilizer x hd hr).Attached z B) :
    TwoMarked.LocalLift.Soluble B ↔
      ∃ P : Rational x, kummer hd (mk2 P) = QuotientAddGroup.mk z := by
  obtain ⟨u,hu,he⟩ := h
  rw [← rational_iff_kummer]
  exact soluble_iff_transport ℚ hd he z.val (isCocycle z).2.1 hu

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.soluble_iff_kummer
