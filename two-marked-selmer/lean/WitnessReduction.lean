import Witness
import FrequencyHex

/-! Interpretation of the finite tests, including the exact integer discriminant. -/

noncomputable section
open Finset WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness
variable {p : ℕ} [Fact p.Prime]

def firstMark (x : Residue p) : E (base x) := locate (base x) (mark x x.2.2.1)
def secondMark (x : Residue p) : E (base x) := locate (base x) (mark x x.2.2.2)

lemma splitGood_iff (x : Residue p) :
    x ∈ splitGood p ↔ (roots (base x)).card = 3 ∧ Independent (firstMark x) (secondMark x) := by
  simp [splitGood, test, readLabel, incidence, choices, firstMark, secondMark]

lemma irredGood_iff (x : Residue p) :
    x ∈ irredGood p ↔ (roots (base x)).card = 0 ∧ Separated (firstMark x) (secondMark x) := by
  simp [irredGood, test, readLabel, incidence, choices, firstMark, secondMark]

lemma stratum_test {x : Residue p} (hx : x ∈ splitGood p ∨ x ∈ irredGood p) :
    (roots (base x)).card = 3 ∨ (roots (base x)).card = 0 :=
  hx.imp (fun h => ((splitGood_iff x).mp h).1) (fun h => ((irredGood_iff x).mp h).1)

lemma distinct_marks {x : Residue p} (hx : x ∈ splitGood p ∨ x ∈ irredGood p) :
    x.2.2.1 ≠ x.2.2.2 := by
  have h : Separated (firstMark x) (secondMark x) := by
    rcases hx with h | h
    · exact separated_of_indep ((splitGood_iff x).mp h).2
    · exact ((irredGood_iff x).mp h).2
  intro eq
  exact h.2.2.1 (by unfold firstMark secondMark; rw [eq])

lemma simple_discr (hp : 101 ≤ p) {c : Pair p}
    (hc : (roots c).card = 3 ∨ (roots c).card = 0) :
    4*c.1^3+27*c.2^2 ≠ 0 := by
  have h₂ := nonzero_two hp
  have h₃ := nonzero_three hp
  have h27 : (27 : ZMod p) ≠ 0 := by
    rw [show (27 : ZMod p) = 3^3 by ring]
    exact pow_ne_zero _ h₃
  intro h
  have ex : ∃ z, c = fromRoots (z,z) := by
    by_cases hz : c.1 = 0
    · rw [hz] at h
      simp [h27] at h
      exact ⟨0, Prod.ext (by simpa [fromRoots] using hz) (by simpa [fromRoots] using h)⟩
    let z := -(3*c.2)/(2*c.1)
    have e : z*(2*c.1) = -(3*c.2) := div_mul_cancel₀ _ (mul_ne_zero h₂ hz)
    have h₁ : c.1 = - (z^2+z*z+z^2) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero h₂ hz))
      linear_combination h + 3 * (z*(2*c.1) - 3*c.2) * e
    refine ⟨z,Prod.ext h₁ ?_⟩
    simp only [fromRoots]
    apply mul_left_cancel₀ h₃
    linear_combination e - 2*z*h₁
  obtain ⟨z,he⟩ := ex
  rw [he, roots_fromRoots] at hc
  simp only [insert_idem] at hc
  by_cases heq : z = -z-z
  · simp [heq.symm] at hc
  · simp [heq] at hc

def reducedModel (x : Residue p) : Affine (ZMod p) :=
  let r := x.2.2.1
  let s := x.2.2.2
  let h := -r-s
  ⟨x.1,0,x.2.1,r*s+r*h+s*h,-(r*s*h)⟩

lemma discr_model (hp : 101 ≤ p) (x : Residue p) :
    (reducedModel x).Δ = -16*(4*(base x).1^3 + 27*(base x).2^2) := by
  have h₂ := nonzero_two hp
  have h₃ := nonzero_three hp
  have h₁₂ : (12 : ZMod p) ≠ 0 := by
    rw [show (12:ZMod p) = 3*2^2 by ring]
    exact mul_ne_zero h₃ (pow_ne_zero _ h₂)
  dsimp [reducedModel, Δ, b₂,b₄,b₆,b₈, base, mark]
  field_simp
  ring

theorem good_reduction (hp : 101 ≤ p) {x : Label}
    (hx : Frequency.residue p x ∈ splitGood p ∨ Frequency.residue p x ∈ irredGood p) :
    ¬ (p : ℤ) ∣ (model x).Δ := by
  have hm : (model x).map (Int.castRingHom (ZMod p)) = reducedModel (Frequency.residue p x) := by
    simp [model, reducedModel, Frequency.residue, WeierstrassCurve.map, third]
  have h₁₆ : (-16 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero,show (16:ZMod p) = 2^4 by ring]
    exact pow_ne_zero _ (nonzero_two hp)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (model x).Δ ≠ 0
  rw [← WeierstrassCurve.map_Δ, hm, discr_model hp]
  exact mul_ne_zero h₁₆ (simple_discr hp (stratum_test hx))

theorem no_root (hp : 101 ≤ p) {x : Residue p} (hx : x ∈ irredGood p) (t : ZMod p) :
    (t-x.2.2.1)*(t-x.2.2.2)*(t+x.2.2.1+x.2.2.2) + (x.1*t+x.2.1)^2/4 ≠ 0 := by
  rw [← cubic_label hp]
  intro h
  have hnil := card_eq_zero.mp ((irredGood_iff x).mp hx).1
  have hm : t+x.1^2/12 ∈ roots (base x) := mem_filter.mpr ⟨mem_univ _,h⟩
  simp [hnil] at hm

theorem span_data (hp : 101 ≤ p) {x : Residue p} (hx : x ∈ splitGood p) :
    let G := E (base x)
    let D := (dbl G).range
    Nat.card (G ⧸ D) = 4 ∧
    (firstMark x : G ⧸ D) ≠ 0 ∧ (secondMark x : G ⧸ D) ≠ 0 ∧
    (firstMark x : G ⧸ D) ≠ secondMark x := by
  obtain ⟨h,k⟩ := (splitGood_iff x).mp hx
  exact ⟨quotient_four hp h, indep_quot.mp k⟩

#print axioms good_reduction
#print axioms no_root
#print axioms span_data
end TwoMarked.Witness
