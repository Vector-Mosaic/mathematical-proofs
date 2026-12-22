import DescentSoluble

/-! # The soluble rational orbits without a strict condition -/
noncomputable section
namespace TwoMarked.Selmer.Descent

def solubleOrbits (x : Label) : Set Glue.RationalOrbit :=
  {c | ∃ B, Glue.rationalOrbit B = c ∧ Orbit.label B = data ℚ x ∧
    TwoMarked.LocalLift.Soluble (Mask.real B) ∧
    ∀ p : Nat.Primes, TwoMarked.LocalLift.Soluble (Glue.atPlace B p)}

variable {x : Label}
    (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (hl : (stabilizer x hd hr).localCondition) (hc : CoverCriterion x)

def solubleEquivalence : Sel₂ x ≃ solubleOrbits x :=
  let S := stabilizer x hd hr
  Equiv.ofBijective (fun c => ⟨S.orbitEmbedding hl c,
    S.realization hl c,rfl,S.realization_label hl c,
    to_soluble hd hr hc (S.realization_attached hl c)⟩) (by
    constructor
    · exact fun _ _ he => (S.orbitEmbedding hl).injective (congrArg Subtype.val he)
    rintro ⟨o,B,hB,hlabel,hreal,hpad⟩
    obtain ⟨z,hz⟩ := from_soluble hd hr hc hlabel hreal hpad
    exact ⟨QuotientAddGroup.mk z,Subtype.ext ((S.orbitEmbedding_eq hl hz).trans hB)⟩)

theorem solubleEquivalence_apply (c : Sel₂ x) :
    (solubleEquivalence hd hr hl hc c).val =
      (stabilizer x hd hr).orbitEmbedding hl c := rfl

include hl hc in
theorem soluble_count : order x = Nat.card (solubleOrbits x) :=
  Nat.card_congr (solubleEquivalence hd hr hl hc)

theorem local_test (F : Type) [Field F] [CharZero F] (hv : LocallyTrivial x F)
    (c : Sel₂ x) :
    localize F hd hv c = 0 ↔
      TwoMarked.LocalLift.HasRoot (coeff F ((stabilizer x hd hr).realization hl c)) := by
  have h := local_root_iff F hd hr hv ((stabilizer x hd hr).realization_attached hl c)
  rw [show (QuotientAddGroup.mk c.out : Sel₂ x) = c from c.out_eq] at h
  exact h

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.solubleEquivalence
#print axioms TwoMarked.Selmer.Descent.local_test
