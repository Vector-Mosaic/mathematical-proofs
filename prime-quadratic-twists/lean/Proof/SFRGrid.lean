import QRGrid
import SIRLines

/-!
# Two projective rows with full inertia

Each displacement at either auxiliary prime is realized by inertia
at that prime. The existing condition away from that prime ensures
that these displacements can be made independently.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

/-- Rows before projection, with both numberings realized by inertia. -/
def RamifiedRows (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∀ s : Fibre E p,
    ∃ δ : H →* Multiplicative (ZMod (p+1)), FullRotation δ ∧ Rotation H χ p δ ∧
    ∃ α : ZMod (p+1) → Tate.Points E.model, RowAt s δ Y α ∧
    ∃ L : ℕ, ∀ q > L, ∀ [Fact q.Prime], χ (frob q) = -1 → ∀ t : Fibre E q,
    ∃ ε : H →* Multiplicative (ZMod (q+1)), FullRotation ε ∧ Rotation H χ q ε ∧ GridAt s t δ ε Y α

/-- Rows and grids at compatible good fibres on a twist. -/
def RamifiedLayers (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∃ s : Fibre E p, UnramRed s ∧
    ∃ δ : H →* Multiplicative (ZMod (p+1)), FullRotation δ ∧ Rotation H χ p δ ∧
    ∃ α : ZMod (p+1) → Tate.Points E.model, RowAt s δ Y α ∧
    ∃ L : ℕ, ∀ q > L, ∀ [Fact q.Prime], χ (frob q) = -1 → ∃ t : Fibre E q, UnramRed t ∧
    ∃ ε : H →* Multiplicative (ZMod (q+1)), FullRotation ε ∧ Rotation H χ q ε ∧ GridAt s t δ ε Y α

theorem RamifiedRows.forget {E : ShortCurve} {Y : Tate.Points E.model} {χ : GQ →* ℤˣ}
    (hr : RamifiedRows E Y χ) : TwoRows E Y χ := by
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hr
  refine ⟨H,hH,ho,hχ,N,?_⟩
  intro p hp _ hi s
  obtain ⟨δ,_,hδ,α,hα,L,hL⟩ := hN p hp hi s
  refine ⟨δ,hδ,α,hα,L,?_⟩
  intro q hq _ hj t
  obtain ⟨ε,_,hε,hβ⟩ := hL q hq hj t
  exact ⟨ε,hε,hβ⟩

theorem RamifiedLayers.forget {E : ShortCurve} {Y : Tate.Points E.model} {χ : GQ →* ℤˣ}
    (hl : RamifiedLayers E Y χ) : TwoLayers E Y χ := by
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hl
  refine ⟨H,hH,ho,hχ,N,?_⟩
  intro p hp _ hi
  obtain ⟨s,hs,δ,_,hδ,α,hα,L,hL⟩ := hN p hp hi
  refine ⟨s,hs,δ,hδ,α,hα,L,?_⟩
  intro q hq _ hj
  obtain ⟨t,ht,ε,_,hε,hβ⟩ := hL q hq hj
  exact ⟨t,ht,ε,hε,hβ⟩

#print axioms RamifiedRows.forget
#print axioms RamifiedLayers.forget

end PrimeTwists.ShaProof
