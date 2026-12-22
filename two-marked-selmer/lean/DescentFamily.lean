import DescentIndependence

/-!
# Counting the nonzero strict classes

Specialize the transversal and the exclusion of the three marked classes
to the actual coordinates. This identifies the arithmetic summand k−1
before introducing any orbit counts.
-/

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent
variable {x : Label} {p : ℕ} [Fact p.Prime]

abbrev strictAt (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :=
  strict (split_smooth hp hx) (padic x p)

abbrev StrictNonzero (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :=
  {s : strictAt hp hx // s ≠ 0}

theorem nonzero_count (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    Nat.card (StrictNonzero hp hx) = Nat.card (strictAt hp hx) - 1 := by
  let : Finite (Sel₂ x) := finite (split_smooth hp hx)
  let : Fintype (strictAt hp hx) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Fintype.card_subtype_eq
    (0 : strictAt hp hx)]
  exact Fintype.card_subtype_compl (fun t : strictAt hp hx => t = 0)

theorem order_count (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    order x = 4 + 4 * Nat.card (StrictNonzero hp hx) := by
  obtain ⟨_,hk,ho,_⟩ := split_order hp hx
  rw [nonzero_count,strictAt]
  omega

theorem exclude_marks (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (h₁ : (curve x).toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
    (h₂ : (curve x).toAffine.Nonsingular (x.2.2.2 : ℚ) 0)
    (h₃ : (curve x).toAffine.Nonsingular (third x : ℚ) 0) :
    let κ := markedClass (split_smooth hp hx)
    κ (.some _ _ h₁) ∉ strictAt hp hx ∧ κ (.some _ _ h₂) ∉ strictAt hp hx ∧
      κ (.some _ _ h₃) ∉ strictAt hp hx := by
  have hn : x.2.2.1 ≠ x.2.2.2 := fun he => Witness.noRepeated hp hx (Or.inl he)
  have e : (Point.some _ _ h₁ : Rational x) + .some _ _ h₂ = -Point.some _ _ h₃ :=
    by
      have e := Witness.mark_sum hn h₁ h₂ h₃
      rw [Subsingleton.elim Witness.instDecidableEqRat_witnessMarked
        (inferInstance : DecidableEq ℚ)] at e
      exact e
  have h := avoid_strict (split_smooth hp hx) (padic x p) _ _
    (markIndependent hp hx h₁ h₂)
  rw [e,neg_neg] at h
  exact h

def markedEquiv (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (h₁ : (curve x).toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
    (h₂ : (curve x).toAffine.Nonsingular (x.2.2.2 : ℚ) 0) :
    strictAt hp hx ≃+ (Sel₂ x ⧸ marks (split_smooth hp hx) (.some _ _ h₁) (.some _ _ h₂)) := by
  letI : Finite (Mod2 (Local (Padic p) x)) := (Witness.mod2_local hp hx).1
  exact strictEquiv (split_smooth hp hx) (padic x p) (local_four hp hx).le _ _
    (markIndependent hp hx h₁ h₂)

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.order_count
#print axioms TwoMarked.Selmer.Descent.exclude_marks
#print axioms TwoMarked.Selmer.Descent.markedEquiv
