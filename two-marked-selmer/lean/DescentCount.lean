import DescentSoluble
import OrbitReducible

/-! # Counting nonzero strict classes and bounding the unrestricted count -/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} {p : ℕ} [Fact p.Prime]

section Split
variable (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (hl : (splitStabilizer hp hx).localCondition) (hc : CoverCriterion x)

include hc in
theorem strict_member (t : StrictNonzero hp hx) :
    (splitStabilizer hp hx).orbitEmbedding hl t.val.val ∈ Mask.source p x := by
  let S := splitStabilizer hp hx
  let c := t.val.val
  let B := S.realization hl c
  have h : S.Attached c.out B := S.realization_attached hl c
  have hs : (QuotientAddGroup.mk c.out : Sel₂ x) ∈ strictAt hp hx := by
    rw [show (QuotientAddGroup.mk c.out : Sel₂ x) = c from c.out_eq]
    exact t.val.property
  have hn : (QuotientAddGroup.mk c.out : Sel₂ x) ≠ 0 := by
    rw [show (QuotientAddGroup.mk c.out : Sel₂ x) = c from c.out_eq]
    exact fun he => t.property (Subtype.ext he)
  obtain ⟨ha,hf⟩ := to_soluble _ _ hc h
  refine ⟨B,rfl,S.label_of_attached h,(strict_nonzero_iff hp hx h hs).mp hn,ha,hf,?_⟩
  intro q he
  have eq : q = (⟨p,Fact.out⟩ : Nat.Primes) := Subtype.ext he
  subst q
  exact (strict_iff_root hp hx h).mp hs

def strictEquivalence : StrictNonzero hp hx ≃ Mask.source p x :=
  Equiv.ofBijective
    (fun t => ⟨(splitStabilizer hp hx).orbitEmbedding hl t.val.val,
      strict_member hp hx hl hc t⟩) (by
    constructor
    · intro t t' he
      exact Subtype.ext (Subtype.ext
        (((splitStabilizer hp hx).orbitEmbedding hl).injective (congrArg Subtype.val he)))
    rintro ⟨o,B,hB,h⟩
    obtain ⟨z,hz⟩ := from_soluble (split_smooth hp hx) (split_sep hp hx) hc
      h.label h.arch h.finite
    have hs := (strict_iff_root hp hx hz).mpr (h.strict ⟨p,Fact.out⟩ rfl)
    have hn := (strict_nonzero_iff hp hx hz hs).mpr h.irred
    exact ⟨⟨⟨_,hs⟩,fun he => hn (congrArg Subtype.val he)⟩,
      Subtype.ext (((splitStabilizer hp hx).orbitEmbedding_eq hl hz).trans hB)⟩)

theorem strictEquivalence_apply (t : StrictNonzero hp hx) :
    (strictEquivalence hp hx hl hc t).val =
      (splitStabilizer hp hx).orbitEmbedding hl t.val.val := rfl

include hl hc in
theorem strict_count :
    TwoMarked.strict order x = (Nat.card (Mask.source p x) : ℝ) := by
  rw [strict_real hp hx,Nat.card_congr (strictEquivalence hp hx hl hc)]

end Split

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.strict_count
