import KDRows
/-!
# Two successive auxiliary primes

The second prime may depend arbitrarily on the first. We only need a
specialization rule at the newer prime. In particular the kernel of the
first rotation need never replace the fixed subgroup H.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {H : Subgroup GQ} {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def RowAt (s : Fibre E p) (δ : H →* Multiplicative (ZMod (p+1)))
    (Y : Tate.Points E.model) (α : ZMod (p+1) → Tate.Points E.model) : Prop :=
  (∀ (h : H) i, Tate.act E.model h (α i) = α ((δ h).toAdd + i)) ∧
  (∑ i, α i) = fibreTrace s • Y ∧
  ∀ (g : GQ) i, s.red (Tate.act E.model g (α i)) = s.F (s.red (Tate.act E.model g Y))

def GridAt (s : Fibre E p) (t : Fibre E q)
    (δ : H →* Multiplicative (ZMod (p+1))) (ε : H →* Multiplicative (ZMod (q+1)))
    (Y : Tate.Points E.model) (α : ZMod (p+1) → Tate.Points E.model) : Prop :=
  ∃ (γ : ZMod (q+1) → Tate.Points E.model)
    (β : ZMod (p+1) → ZMod (q+1) → Tate.Points E.model),
    RowAt t ε Y γ ∧
    (∀ (h : H) i j, Tate.act E.model h (β i j) =
      β ((δ h).toAdd + i) ((ε h).toAdd + j)) ∧
    (∀ j, (∑ i, β i j) = fibreTrace s • γ j) ∧
    (∀ i, (∑ j, β i j) = fibreTrace t • α i) ∧
    ∀ (g : GQ) i j, t.red (Tate.act E.model g (β i j)) =
      t.F (t.red (Tate.act E.model g (α i)))

def UnramRed (s : Fibre E p) : Prop :=
  ∀ g : GQ, Inr p g → ∀ P, s.red (Tate.act E.model g P) = s.red P

def TwoRows (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∀ s : Fibre E p,
    ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H χ p δ ∧
    ∃ α : ZMod (p+1) → Tate.Points E.model, RowAt s δ Y α ∧
    ∃ L : ℕ, ∀ q > L, ∀ [Fact q.Prime], χ (frob q) = -1 → ∀ t : Fibre E q,
    ∃ ε : H →* Multiplicative (ZMod (q+1)), Rotation H χ q ε ∧ GridAt s t δ ε Y α

def TwoLayers (E : ShortCurve) (Y : Tate.Points E.model) (χ : GQ →* ℤˣ) : Prop :=
  ∃ (H : Subgroup GQ) (_h : H.Normal), IsOpen (H : Set GQ) ∧
    (∀ h : H, χ h = 1) ∧ ∃ N : ℕ, ∀ p > N, ∀ [Fact p.Prime],
    χ (frob p) = -1 → ∃ s : Fibre E p, UnramRed s ∧
    ∃ δ : H →* Multiplicative (ZMod (p+1)), Rotation H χ p δ ∧
    ∃ α : ZMod (p+1) → Tate.Points E.model, RowAt s δ Y α ∧
    ∃ L : ℕ, ∀ q > L, ∀ [Fact q.Prime], χ (frob q) = -1 → ∃ t : Fibre E q, UnramRed t ∧
    ∃ ε : H →* Multiplicative (ZMod (q+1)), Rotation H χ q ε ∧ GridAt s t δ ε Y α

end PrimeTwists.Descent
