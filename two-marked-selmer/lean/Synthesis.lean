import ArithmeticCells
import Moving
import Ordinary
import Ranges
import Upper
import Target

/-! # Arithmetic quantities and assembled reduction -/

noncomputable section
open Filter Topology Finset
open TwoMarked.Coverage TwoMarked.Comparison TwoMarked.Exhaust
open scoped Classical
namespace TwoMarked

open Moving

/-- The estimates required after ordinary labels have been counted. -/
structure WeightedRanges {m : ℕ} [NeZero m] (u : Quad m) : Prop where
  flags : negligible (unitFamily u) Moving.count Moving.short
  projections : negligible (unitFamily u) Moving.count middle
  distinguished : negligible (unitFamily u) weight marked
  cubic : negligible (unitFamily u) weight field

theorem WeightedRanges.tendsto {m : ℕ} [NeZero m] {u : Quad m} (hu : Witnessed u)
    (h : WeightedRanges u) : Tendsto (largeMean (unitFamily u) Selmer.order 84) atTop (𝓝 0) :=
  weighted u ⟨Ordinary.tendsto_minor 84 le_rfl, h.flags, h.projections, h.distinguished, h.cubic⟩
    (Eventually.of_forall (Exhaust.nonnegative hu))

/-- An integral orbit system on a single witnessed class, with its
truncated local comparisons. -/
structure StrictSieve (O C : Type) {m : ℕ} (u : Quad m) where
  P : ℕ → ℕ
  W : ℕ → ℕ → Label → Window O C
  increasing : Tendsto P atTop atTop
  sound : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N, (W q N x).Sound (P q) x
  size : ∀ q, ∀ᶠ N in atTop, ∀ x ∈ unitFamily u N,
    Selmer.order x = 4 * ((W q N x).classes.card + 1)
  volume : ∀ q, WitnessInputs (P q) (finiteMean (unitFamily u) P W q)
  exceptions : ResidueInputs (unitFamily u) 84 P W

theorem StrictSieve.toMasks {O C : Type} {m : ℕ} [NeZero m] {u : Quad m}
    (s : StrictSieve O C u) (hu : Witnessed u) (h : WeightedRanges u) :
    MaskInputs (unitFamily u) Selmer.order :=
  toMaskInputsOfWitness (unitFamily u) Selmer.order 84 s.P s.W
    (fun _ _ hx => (mem_below.mp hx).2) s.sound s.size s.volume
    (s.exceptions.bad (by decide)) (h.tendsto hu) s.increasing

/-- Composition theorem only. The three geometric and counting inputs
are named in full. The exact unconditional target is ExactAverage. -/
theorem synthesis {O C : Type}
    (upper : UpperBound.Inputs O C)
    (lower : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → Nonempty (StrictSieve O C u))
    (estimates : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u → WeightedRanges u) :
    ExactAverage := by
  have h : ∀ (m : ℕ) [NeZero m] (u : Quad m), Witnessed u →
      MaskInputs (unitFamily u) Selmer.order := by
    intro m hm u hu
    obtain ⟨s⟩ := lower m u hu
    exact s.toMasks hu (estimates m u hu)
  exact ⟨fun _ hΔ => Selmer.finite hΔ, unrestricted (UpperBound.upper upper) h,
    fun _ _ _ hU => remove_witnesses (UpperBound.upper upper) h _ hU⟩

#print axioms synthesis
#print axioms Exhaust.nonnegative

end TwoMarked
