import KDEuler

/-!
# Before projection to either twist

A row indexed by the projective line has the Hecke sum and reduces to
the Frobenius of its centre. These conditions can be added with arbitrary
integer coefficients before any choice of a component.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

def Row {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)
    {H : Subgroup GQ} (δ : H →* Multiplicative (ZMod (p+1)))
    (X : Tate.Points B.model) : Prop :=
  ∃ β : ZMod (p+1) → Tate.Points B.model,
    (∀ (h : H) i, Tate.act B.model h (β i) = β ((δ h).toAdd + i)) ∧
    (∑ i, β i) = fibreTrace s • X ∧
    ∀ (g : GQ) i, s.red (Tate.act B.model g (β i)) =
      s.F (s.red (Tate.act B.model g X))

def Rows (B : ShortCurve) (X : Tate.Points B.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∀ s : Fibre B p,
      ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H χ p δ ∧ Row s δ X

theorem row_sum {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {H : Subgroup GQ} {δ : H →* Multiplicative (ZMod (p+1))}
    {I : Type} [Fintype I] (X : I → Tate.Points B.model) (c : I → ℤ)
    (h : ∀ i, Row s δ (X i)) : Row s δ (∑ i, c i • X i) := by
  choose β hβ hs hr using h
  refine ⟨fun k => ∑ i, c i • β i k, ?_, ?_, ?_⟩
  · intro g k
    simp only [map_sum, map_zsmul, hβ]
  · rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, hs, smul_comm]
  · intro g k
    simp only [map_sum, map_zsmul, hr]

#print axioms row_sum

end PrimeTwists.Descent
