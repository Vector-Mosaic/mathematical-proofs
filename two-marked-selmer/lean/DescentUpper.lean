import DescentCount

/-! # Unrestricted Selmer count

A rational root in any specified slot contributes at most one orbit.
No independence of the three finite marked points is required.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (hl : (stabilizer x hd hr).localCondition) (hc : CoverCriterion x)

include hc hl in
theorem source_finite (q : ℕ) : Finite (Mask.source q x) := by
  let : Finite (Sel₂ x) := finite hd
  let S := stabilizer x hd hr
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_range (S.orbitEmbedding hl)).subset
  rintro o ⟨B,hB,h⟩
  obtain ⟨z,hz⟩ := from_soluble hd hr hc h.label h.arch h.finite
  exact ⟨QuotientAddGroup.mk z,(S.orbitEmbedding_eq hl hz).trans hB⟩

theorem reducible_order :
    Nat.card {c : Sel₂ x // ¬ Orbit.Irreducible ((stabilizer x hd hr).realization hl c)} ≤ 4 := by
  let S := stabilizer x hd hr
  refine (Orbit.at_most_four (X := fun c : {c : Sel₂ x // ¬ Orbit.Irreducible (S.realization hl c)}
    => S.realization hl c.val) (delta ℚ hd) (separate ℚ hr) (fun c => S.realization_label hl c.val)
    ?_ (fun c => c.property)).2
  intro c d he
  exact Subtype.ext ((S.orbitEmbedding hl).injective (Glue.rationalOrbit_eq.mpr he).symm)

include hc in
theorem irred_member (c : Sel₂ x)
    (hir : Orbit.Irreducible ((stabilizer x hd hr).realization hl c)) :
    (stabilizer x hd hr).orbitEmbedding hl c ∈ Mask.source 0 x := by
  let S := stabilizer x hd hr
  obtain ⟨ha,hf⟩ := to_soluble hd hr hc (S.realization_attached hl c)
  exact ⟨_,rfl,S.realization_label hl c,hir,ha,hf,fun p he => (p.property.ne_zero he).elim⟩

def irredEquivalence :
    {c : Sel₂ x // Orbit.Irreducible ((stabilizer x hd hr).realization hl c)} ≃ Mask.source 0 x :=
  Equiv.ofBijective
    (fun t => ⟨(stabilizer x hd hr).orbitEmbedding hl t.val,
      irred_member hd hr hl hc t.val t.property⟩) (by
    let S := stabilizer x hd hr
    constructor
    · intro t t' he
      exact Subtype.ext ((S.orbitEmbedding hl).injective (congrArg Subtype.val he))
    rintro ⟨o,B,hB,h⟩
    obtain ⟨z,hz⟩ := from_soluble hd hr hc h.label h.arch h.finite
    have he := S.orbitEmbedding_eq hl hz
    have hi : Orbit.Irreducible (S.realization hl (QuotientAddGroup.mk z)) := by
      obtain ⟨g,hg⟩ := Glue.rationalOrbit_eq.mp he
      change g • B = S.realization hl (QuotientAddGroup.mk z) at hg
      rw [← hg,Mask.irred_smul]
      exact h.irred
    exact ⟨⟨_,hi⟩,Subtype.ext (he.trans hB)⟩)

include hl hc in
theorem upper_count : order x ≤ 4 + Nat.card (Mask.source 0 x) := by
  let : Finite (Sel₂ x) := finite hd
  let : Fintype (Sel₂ x) := Fintype.ofFinite _
  let P := fun c => Orbit.Irreducible ((stabilizer x hd hr).realization hl c)
  have he := reducible_order hd hr hl
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl P] at he
  rw [order,← Nat.card_congr (irredEquivalence hd hr hl hc),Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,add_comm]
  exact Nat.sub_le_iff_le_add'.mp he

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.source_finite
#print axioms TwoMarked.Selmer.Descent.upper_count
