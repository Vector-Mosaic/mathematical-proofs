import GlueInvariant
import Comparison

/-! # The finite sieve on actual integral and rational tensor classes -/

noncomputable section
open scoped Classical
open TwoMarked.Orbit TwoMarked.Comparison
namespace TwoMarked.Glue

variable (R : Finset IntegralOrbit) (C : Finset RationalOrbit) (ex : IntegralOrbit → ℕ → Prop)

/-- C consists of genuine rational classes and R consists of all integral
orbits admitted by the current finite mask. -/
def window : Window IntegralOrbit RationalOrbit where
  raw := R
  classes := C
  owner o := if forget o ∈ C then some (forget o) else none
  support := orbitSupport
  mult := orbitMult
  exceptional := ex

def Complete : Prop := ∀ o, forget o ∈ C → o ∈ R

theorem window_owner (o : IntegralOrbit) (c : RationalOrbit) :
    (window R C ex).owner o = some c ↔ c ∈ C ∧ forget o = c := by
  change (if forget o ∈ C then some (forget o) else none) = some c ↔ _
  by_cases he : forget o = c
  · simp [he]
  · split <;> simp [he]

theorem window_fibre (hall : Complete R C) {c : RationalOrbit} (hc : c ∈ C)
    (o : IntegralOrbit) : o ∈ (window R C ex).fibre c ↔ forget o = c := by
  simp only [Window.fibre, Finset.mem_filter, window_owner]
  exact ⟨fun h => h.2.2,fun h => ⟨hall o (h ▸ hc),hc,h⟩⟩

theorem window_represented (hall : Complete R C) (hl : ∀ c ∈ C, LocallyIntegral c)
    (c : RationalOrbit) (hc : c ∈ C) : ((window R C ex).fibre c).Nonempty := by
  obtain ⟨o,ho⟩ := (locallyIntegral_iff c).mp (hl c hc)
  exact ⟨o,(window_fibre R C ex hall hc o).mpr ho⟩

theorem window_glue (hall : Complete R C) (hr : ∀ c ∈ C, Regular c)
    (hf : ∀ c ∈ C, Free c) (c : RationalOrbit) (hc : c ∈ C)
    (o : IntegralOrbit) (ho : o ∈ (window R C ex).fibre c) :
    Nonempty (↥((window R C ex).fibre c) ≃
      ((p : ↥((window R C ex).support o)) → Fin ((window R C ex).mult o p))) := by
  have he : rationalOrbit (rationalize o.out) = c :=
    (forget_out o).trans ((window_fibre R C ex hall hc _).mp ho)
  let e : ↥((window R C ex).fibre c) ≃ fibre (rationalize o.out) :=
    Equiv.subtypeEquivRight fun v => by
      change v ∈ (window R C ex).fibre c ↔ forget v = rationalOrbit (rationalize o.out)
      rw [window_fibre R C ex hall hc, he]
  exact ⟨e.trans (fibre_fin_equiv ((regular_int he).mp (hr c hc)) ((free_of he).mp (hf c hc)))⟩

theorem window_supported (o : IntegralOrbit) (p : ℕ)
    (hp : p ∈ (window R C ex).support o) :
    p.Prime ∧ 1 < (window R C ex).mult o p :=
  supported (A := o.out) hp

end TwoMarked.Glue

#print axioms TwoMarked.Glue.window_glue
#print axioms TwoMarked.Glue.window_represented
