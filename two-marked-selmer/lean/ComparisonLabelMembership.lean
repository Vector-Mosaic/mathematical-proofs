import ComparisonLabelWindow
import MaskUniform

/-! # Matching the entire window support, including zero weights -/

noncomputable section
open scoped Classical
namespace TwoMarked.Comparison.Tensor
open Coverage LocalLift Glue

variable {m : ℕ} [NeZero m] {u : Quad m} {q P N : ℕ} {z : Index → ℤ} {x y : Label}

theorem HasLabel.unique (hx : HasLabel z x) (hy : HasLabel z y) : x = y := by
  have he := labels_injective (((hasLabel_iff z).mp hx).symm.trans ((hasLabel_iff z).mp hy))
  simpa [Selmer.Descent.data,Prod.ext_iff] using he

theorem window_of_atCut {R : Set Label} (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P)
    (hz : atCut (tests u q) P z ≠ 0)
    (hi : Orbit.Irreducible (ratMat z)) (ha : Soluble (Mask.real (ratMat z)))
    (hx : x ∈ below R N) (he : Mask.Eligible x) (hl : HasLabel z x) :
    Frequency.residue m x = u ∧ integralOrbit (integralMat z) ∈ (Mask.W q P x).raw := by
  obtain ⟨y,hu,hpass,_⟩ := passes_of_atCut hP hm hq hz hi ha
  obtain rfl : x = y := hl.unique hpass.label
  exact ⟨hu, (Mask.mem_W hx he).mpr ((Mask.raw_iff
    (B := rationalize (integralMat z)) rfl).mpr hpass)⟩

/-- No contribution is left over from integral tensors that fail a local test. -/
theorem atCut_indicator {R : Set Label} (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P)
    (hi : Orbit.Irreducible (ratMat z)) (ha : Soluble (Mask.real (ratMat z)))
    (hx : x ∈ below R N) (he : Mask.Eligible x) (hl : HasLabel z x) :
    atCut (tests u q) P z =
      if Frequency.residue m x = u ∧ integralOrbit (integralMat z) ∈ (Mask.W q P x).raw
      then (Mask.W q P x).truncated P (integralOrbit (integralMat z)) else 0 := by
  split
  next h => exact atCut_eq_window h.1 h.2
  next h => exact of_not_not (fun hz => h (window_of_atCut hP hm hq hz hi ha hx he hl))

/-- The upper bound takes q=0 and the sole residue class modulo one.
Eligibility and irreducibility are required only when matching a specific
label to the window. The upper estimate may count additional tensors. -/
theorem unrestricted_indicator (hP : 3 ≤ P)
    (hi : Orbit.Irreducible (ratMat z)) (ha : Soluble (Mask.real (ratMat z)))
    (hx : x ∈ below Set.univ N) (he : Mask.Eligible x) (hl : HasLabel z x) :
    atCut (tests (0 : Quad 1) 0) P z =
      if integralOrbit (integralMat z) ∈ (Mask.W 0 P x).raw
      then (Mask.W 0 P x).truncated P (integralOrbit (integralMat z)) else 0 := by
  rw [atCut_indicator hP (by omega) (by omega) hi ha hx he hl]
  simp [Subsingleton.elim (Frequency.residue 1 x) (0 : Quad 1)]

/-- On a witnessed class, every contributing point of the bounded, real
soluble, irreducible locus belongs to exactly one labelled window. -/
theorem witnessed_window (hw : Exhaust.Witnessed u) (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P)
    (hz : atCut (tests u q) P z ≠ 0)
    (hi : Orbit.Irreducible (ratMat z)) (ha : Soluble (Mask.real (ratMat z)))
    (ht : ∀ y, HasLabel z y → height y ≤ N) :
    ∃! x, x ∈ Exhaust.unitFamily u N ∧ integralOrbit (integralMat z) ∈ (Mask.W q P x).raw := by
  obtain ⟨x,hu,hpass,hd⟩ := passes_of_atCut hP hm hq hz hi ha
  have hx : x ∈ Exhaust.unitFamily u N := mem_below.mpr
    ⟨Finset.mem_singleton.mpr hu,ht x hpass.label,hd⟩
  have ho : integralOrbit (integralMat z) ∈ (Mask.W q P x).raw :=
    (Mask.mem_W hx (Mask.eligible hw hx)).mpr
      ((Mask.raw_iff (B := rationalize (integralMat z)) rfl).mpr hpass)
  exact ⟨x,⟨hx,ho⟩,fun _ hy => Mask.unique_label hy.2 ho⟩

#print axioms atCut_indicator
#print axioms unrestricted_indicator
#print axioms witnessed_window

end TwoMarked.Comparison.Tensor
