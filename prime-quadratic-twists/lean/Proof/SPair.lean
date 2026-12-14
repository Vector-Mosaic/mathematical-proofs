import SOne
import SZero
import SFRPair

/-!
# A nontorsion genus sum gives two finite Tate–Shafarevich groups

No analytic assumptions enter this implication. In particular it applies
directly to genus sums certified using finite reductions.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent Canonical Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

theorem RamifiedPair.finite {D : ℤ} (κ : QuadraticAction D)
    (hD : D < 0) (hcc : κ.χ cc = -1) {E E' : ShortCurve}
    (h : RamifiedPair E E' κ.χ) : Finite E.model.sha ∧ Finite E'.model.sha := by
  obtain ⟨Y,hY,hL,Z,hZ,hχ,hA⟩ := h
  exact ⟨finite_rational E _ hcc Y hY hL, finite_anti E' κ hD hcc Z hZ hχ hA⟩

variable {B : ShortCurve} {D d : ℤ}

theorem finite_collection {X : Images} (P : Parameter B (conductor B))
    (hx : Parametrizes B P X) (h : HeegnerPair (conductor B) D d)
    (Y : ClassPoint B D d) (hc : collection X B D d Y) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    Finite (B.twist D hD).model.sha ∧ Finite (B.twist d hd).model.sha := by
  have hneg : D*d < 0 := h.imag.trans (by decide)
  have hcc : (Y.qD.mul Y.qd).χ cc = -1 :=
    Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) hneg
  have hr := ramified_collection_rows P hx Y hc
  rcases ramified_pair_of_rows Y hneg hr hy hD hd with H | H
  · exact (RamifiedPair.finite _ hneg hcc H).symm
  · exact RamifiedPair.finite _ hneg hcc H

theorem finite_sheet (P : Parameter B (conductor B))
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    Finite (B.twist D hD).model.sha ∧ Finite (B.twist d hd).model.sha := by
  obtain ⟨κ,hcc,hpair⟩ := ramified_pair P S hy hD hd
  have hneg : D*d < 0 := S.h.imag.trans (by decide)
  rcases hpair with H|H
  · exact (RamifiedPair.finite κ hneg hcc H).symm
  · exact RamifiedPair.finite κ hneg hcc H

#print axioms finite_collection
#print axioms finite_sheet
end PrimeTwists.ShaProof
