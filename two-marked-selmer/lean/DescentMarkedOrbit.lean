import DescentCount
import DescentCover

/-!
# Rational orbits and the quotient by the two marked classes

The inverse map from a quotient class first chooses its unique representative
with zero localization. This gives a tensor with the strict branch test at p.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} {p : ℕ} [Fact p.Prime]
    (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)

def markedSubgroup : AddSubgroup (Sel₂ x) :=
  marks (split_smooth hp hx)
    (.some _ _ (Witness.mark_ns hp hx (Or.inl rfl)))
    (.some _ _ (Witness.mark_ns hp hx (Or.inr (Or.inl rfl))))

abbrev MarkedNonzero :=
  {c : Sel₂ x ⧸ markedSubgroup hp hx // c ≠ 0}

def strictToMarked : StrictNonzero hp hx ≃ MarkedNonzero hp hx :=
  let e := markedEquiv hp hx (Witness.mark_ns hp hx (Or.inl rfl))
    (Witness.mark_ns hp hx (Or.inr (Or.inl rfl)))
  e.toEquiv.subtypeEquiv (by
    intro a
    have he : e 0 = 0 := rfl
    exact ⟨fun h hn => h (e.injective (hn.trans he.symm)),
      fun h hn => h ((congrArg e hn).trans he)⟩)

theorem strictToMarked_apply (t : StrictNonzero hp hx) :
    (strictToMarked hp hx t).val = QuotientAddGroup.mk t.val.val := rfl

variable (hl : (splitStabilizer hp hx).localCondition)

def markedOrbits : MarkedNonzero hp hx ≃ Mask.source p x :=
  (strictToMarked hp hx).symm.trans (strictEquivalence hp hx hl (coverCriterion (split_smooth hp hx)))

theorem markedOrbits_apply (t : StrictNonzero hp hx) :
    (markedOrbits hp hx hl (strictToMarked hp hx t)).val =
      (splitStabilizer hp hx).orbitEmbedding hl t.val.val := by
  rw [markedOrbits,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem unique_marked_rep (a : MarkedNonzero hp hx) :
    ∃! t : StrictNonzero hp hx, (QuotientAddGroup.mk t.val.val : Sel₂ x ⧸ markedSubgroup hp hx) = a.val := by
  refine ⟨(strictToMarked hp hx).symm a,?_,fun t ht => ?_⟩
  · exact congrArg Subtype.val ((strictToMarked hp hx).apply_symm_apply _)
  · exact (strictToMarked hp hx).eq_symm_apply.mpr (Subtype.ext ht)

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.markedOrbits
#print axioms TwoMarked.Selmer.Descent.unique_marked_rep
