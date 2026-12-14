import QRBounds
import QRSelect

/-!
# The prime power descent interface

A test probes the values of a cocycle at squares of Frobenius elements.
A control constant measures the possible loss on restriction to the kernel
of the torsion representation.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent TauCeti IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

attribute [-instance] DivisionRing.toRatAlgebra in
section

def placesQ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
    SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ) :=
  Classical.choose places

structure Sel (E : ShortCurve) (m : ℕ) (z : GQ → Tate.Points E.model) : Prop where
  pos : 0 < m
  lc : IsLocallyConstant z
  coc : ∀ g h, z (g*h) = z g + Tate.act E.model g (z h)
  tor : ∀ g, m • z g = 0
  local_mem : ∀ v : HeightOneSpectrum (𝓞 ℚ),
    E.model.torsionRes (placesQ v) m (globalClass E.model m z lc coc tor) ∈
      ((E.model⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr pos.ne').isUnit).range

variable {E : ShortCurve} {m : ℕ} {z : GQ → Tate.Points E.model}

def Sel.Killed (h : Sel E m z) (p : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v).1 = p →
    E.model.torsionRes (placesQ v) m (globalClass E.model m z h.lc h.coc h.tor) = 0

theorem Sel.test (h : Sel E m z) : TestMap E m 1 z :=
  ⟨by simpa using h.coc, h.tor⟩

def FullOrder (E : ShortCurve) (m : ℕ) (z : GQ → Tate.Points E.model) : Prop :=
  ∀ (d : ℕ) (X : Tate.Points E.model), (∀ g, d • z g = Tate.act E.model g X - X) → m ∣ d

def Control (E : ShortCurve) (m C : ℕ) : Prop :=
  ∀ z : GQ → Tate.Points E.model, TestMap E m 1 z →
  (∀ g, Quiet E m g → z g = 0) →
    ∃ X : Tate.Points E.model, m • X = 0 ∧ ∀ g, C • z g = Tate.act E.model g X - X

def Inert (E : ShortCurve) (χ : GQ →* ℤˣ) (m q : ℕ) : Prop :=
  χ (frob q) = -1 ∧
  (∃ u : GQ, ∀ X : Tate.Points E.model, m • X = 0 →
    Tate.act E.model (frob q) X = Tate.act E.model (u * cc * u⁻¹) X) ∧
  Nat.card {X : Tate.Points E.model // m • X = 0 ∧
    Tate.act E.model (frob q) X = X} ≤ 2 * m

def Rotates (E : ShortCurve) (m C : ℕ) : Prop :=
  ∀ V : Tate.Points E.model, m • V = 0 → ∀ ε : ℤˣ, ∃ g : GQ,
    addOrderOf V ∣ C * addOrderOf (Tate.act E.model g V +
      (ε : ℤ) • Tate.act E.model cc (Tate.act E.model g V))

end
end PrimeTwists.ShaProof
