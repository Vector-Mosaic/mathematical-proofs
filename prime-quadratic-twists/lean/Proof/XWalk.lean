import XClose
import XArc
import XRelation

/-!
# The CM four-cycle gives a walk over the prime field

The same quotient character follows the order-eleven point around
the four isogenies. The norm-103 endomorphism fixes these points and
has vanishing tangent, so their markings and the four steps descend.
The degree-one map closing the cycle preserves the marking, as does
negation. This identifies the final vertex with the first one.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

variable {K : Type} [Field K] [IsAlgClosed K] [CharP K 103] [Algebra R K]
  {F : Domain} {ρ : 𝓞 F.K →+* K}

/-- A walk in the finite graph together with the CM points represented by
its vertices, in the order of the classes 1, j³, j², j. -/
theorem has_walk (D : Family K F ρ) (hdisc : NumberField.discr F.K = -39)
    (J : F.A) (α : 𝓞 F.K) (hI : J.val ^ 4 = Ideal.span {α})
    (hn : Ideal.absNorm J.val = 2) (hi : orderOf (ClassGroup.mk0 J) = 4)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod 11) (hq : q α = -1)
    (hπ : Ideal.absNorm (Ideal.span {3 + 2*α}) = 103) (hρ : ρ (3 + 2*α) = 0)
    (T : (D.W 1).toAffine.Point) (ht : addOrderOf T = 11)
    (hT : Line (F := F) (D.action 1) q T) :
    let j := ClassGroup.mk0 J
    ∃ (A B C Z : Vertex) (U : (D.W (j^3)).toAffine.Point)
        (V : (D.W (j^2)).toAffine.Point) (W : (D.W j).toAffine.Point),
      valid A.1 A.2 ∧ edge A B ∧ edge B C ∧ edge C Z ∧ edge Z A ∧
      addOrderOf U = 11 ∧ Line (F := F) (D.action (j^3)) q U ∧
      addOrderOf V = 11 ∧ Line (F := F) (D.action (j^2)) q V ∧
      addOrderOf W = 11 ∧ Line (F := F) (D.action j) q W ∧
      mark T = vertex K A ∧ mark U = vertex K B ∧
      mark V = vertex K C ∧ mark W = vertex K Z := by
  let j := ClassGroup.mk0 J
  let π := 3 + 2*α
  have hc : 0 < F.c := by rw [Domain.c, hdisc]; decide
  have hqπ : q π = 1 := by
    dsimp only [π]
    rw [map_add, map_mul, map_ofNat, map_ofNat, hq]
    ring
  obtain ⟨e₁,e₂,e₃,e₄,d,h₁,h₂,h₃,h₄,hd,hclose⟩ := close_cycle D hdisc J α hI hn hi q hq T hT
  let U := (Hom.ofIsogeny e₁).pointMap T
  let V := (Hom.ofIsogeny e₂).pointMap U
  let W := (Hom.ofIsogeny e₃).pointMap V
  let P := (Hom.ofIsogeny e₄).pointMap W
  have hu : addOrderOf U = 11 := preserved_order e₁ (by rw [h₁.1]; decide) T ht
  have hv : addOrderOf V = 11 := preserved_order e₂ (by rw [h₂.1]; decide) U hu
  have hw : addOrderOf W = 11 := preserved_order e₃ (by rw [h₃.1]; decide) V hv
  have hp : addOrderOf P = 11 := preserved_order e₄ (by rw [h₄.1]; decide) W hw
  have hU := h₁.2.maps hT
  have hV := h₂.2.maps hU
  have hW := h₃.2.maps hV
  obtain ⟨A, mT⟩ := has_vertex D hc π hπ hρ q hqπ 1 T ht hT
  obtain ⟨B, mU⟩ := has_vertex D hc π hπ hρ q hqπ (j^3) U hu hU
  obtain ⟨C, mV⟩ := has_vertex D hc π hπ hρ q hqπ (j^2) V hv hV
  obtain ⟨Z, mW⟩ := has_vertex D hc π hπ hρ q hqπ j W hw hW
  have mP : mark P = vertex K A := calc
    _ = mark ((Hom.ofIsogeny d).pointMap P) := (mark_iso_pointMap d hd P hp).symm
    _ = mark (-T) := congrArg mark hclose
    _ = mark T := mark_neg T
    _ = _ := mT
  refine ⟨A,B,C,Z,U,V,W,?_,?_,?_,?_,?_,hu,hU,hv,hV,hw,hW,mT,mU,mV,mW⟩
  · apply valid_lift K
    rw [← mT]
    have h₂K : (2 : K) ≠ 0 := by
      rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff K 103]
      decide
    exact valid_mark h₂K ht
  · exact has_edge D hc π hπ hρ q hqπ e₁ h₁.1 h₁.2 T ht hT mT mU
  · exact has_edge D hc π hπ hρ q hqπ e₂ h₂.1 h₂.2 U hu hU mU mV
  · exact has_edge D hc π hπ hρ q hqπ e₃ h₃.1 h₃.2 V hv hV mV mW
  · exact has_edge D hc π hπ hρ q hqπ e₄ h₄.1 h₄.2 W hw hW mW mP

#print axioms has_walk

end PrimeTwists.Marked11
