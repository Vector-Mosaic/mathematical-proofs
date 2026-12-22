import DescentFamily
import ArithmeticCells
import Ranges

/-! # The short-range summand as actual strict label-class pairs -/

noncomputable section
namespace TwoMarked.Moving

open TwoMarked.Selmer TwoMarked.Selmer.Descent Finset
open scoped Classical

variable {q : ℕ} [Fact q.Prime]

def classes (hq : 101 ≤ q) (x : Label) : Finset (Sel₂ x) :=
  if hx : Frequency.residue q x ∈ Witness.splitGood q then
    let : Finite (Sel₂ x) := finite (split_smooth hq hx)
    let : Fintype (StrictNonzero hq hx) := Fintype.ofFinite _
    univ.image (fun s : StrictNonzero hq hx => (s.1 : Sel₂ x))
  else ∅

theorem classes_card {x : Label} (hq : 101 ≤ q)
    (hx : Frequency.residue q x ∈ Witness.splitGood q) :
    ((classes hq x).card : ℝ) = count x := by
  have hc : (classes hq x).card = Nat.card (StrictNonzero hq hx) := by
    unfold classes
    rw [dite_eq_left hx]
    let : Finite (Sel₂ x) := finite (split_smooth hq hx)
    let : Fintype (StrictNonzero hq hx) := Fintype.ofFinite _
    have hi : Function.Injective (fun s : StrictNonzero hq hx => (s.1 : Sel₂ x)) :=
      fun _ _ he => Subtype.ext (Subtype.ext he)
    rw [card_image_of_injective _ hi, card_univ, Nat.card_eq_fintype_card]
  rw [hc, count, TwoMarked.strict, order_count hq hx]
  push_cast
  ring

abbrev StrictPair := Σ x : Label, Sel₂ x

def shortPairs (hq : 101 ≤ q) (B : ℕ → Finset Label) (N : ℕ) : Finset StrictPair :=
  ((B N).filter (short N)).sigma (classes hq)

theorem card_shortPairs (hq : 101 ≤ q) (B : ℕ → Finset Label) (N : ℕ)
    (hx : ∀ x ∈ B N, Frequency.residue q x ∈ Witness.splitGood q) :
    ((shortPairs hq B N).card : ℝ) = total B count short N := by
  rw [shortPairs,card_sigma,Nat.cast_sum,total]
  exact sum_congr rfl (fun x he => classes_card hq (hx x (mem_filter.mp he).1))

end TwoMarked.Moving

#print axioms TwoMarked.Moving.card_shortPairs

