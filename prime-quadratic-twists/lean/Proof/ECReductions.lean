import ECIdealData

/-!
# Reduction of ordinary ideal lattices and the Deuring theorem

The family consists of the reductions of ℂ/𝔞 with their CM actions.
The maps correspond to ideal inclusions. Neither these data nor the
lifting statement involve a level, a torsion generator, or an embedding
into an Eichler order.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
open scoped nonZeroDivisors

/-- Isogenies induced by I𝔞 ⊆ 𝔞, including the factorization of z
through this inclusion for z ∈ I. -/
structure Family (K : Type) [Field K] (F : Domain) (ρ : 𝓞 F.K →+* K) where
  W : F.Pic → WeierstrassCurve K
  [ell : ∀ i, (W i).IsElliptic]
  action : ∀ i, 𝓞 F.K →+* Endo (W i)
  type : ∀ i, (tangent (W i)).comp (action i) = ρ
  inclusion : ∀ (I : F.A) (i j : F.Pic), j = ClassGroup.mk0 I * i →
    ∃ e : Isogeny (W j).toAffine (W i).toAffine, e.degree = Ideal.absNorm I.val ∧
      Intertwines (F := F) (action j) (action i) e ∧
      ∀ z ∈ I.val, z ≠ 0 → ∃ d : Isogeny (W i).toAffine (W j).toAffine,
        action j z = Hom.ofIsogeny (d.comp e)

attribute [instance] Family.ell

/-- The unlevelled Deuring correspondence of the specified tangent type.
Each supersingular curve with this action has a unique ideal class,
with isomorphisms allowed between the underlying CM curves. -/
structure Deuring {ρ : 𝓞 F.K →+* K} (D : Family K F ρ) : Prop where
  supersingular : ∀ i, ∃ x y : Endo (D.W i), x*y ≠ y*x
  lift : ∀ (W : WeierstrassCurve K) [W.IsElliptic],
    (∃ x y : Endo W, x*y ≠ y*x) →
    ∀ a : 𝓞 F.K →+* Endo W, (tangent W).comp a = ρ →
      ∃! i : F.Pic, ∃ e : Isogeny W.toAffine (D.W i).toAffine, e.degree = 1 ∧
        Intertwines (F := F) a (D.action i) e

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

/-- Compatibility with specialization of the modular parametrization.
The image comes from evaluation at the given CM character on the
cyclic subgroup. Every object is evaluated by the same function v. -/
def Evaluates {ρ : 𝓞 F.K →+* s.field} (D : Family s.field F ρ)
    (v : Values n s) (Y : Packet n F → s.points) : Prop :=
  ∀ (i : F.Pic) (q : 𝓞 F.K →ₐ[ℤ] ZMod n) (T : (D.W i).toAffine.Point),
    addOrderOf T = n → Line (F := F) (D.action i) q T → v.atPair (D.W i) T = Y (q,i)

/-- Required specialization at each place, also on conjugating the
input points. The inert and split clauses use the same family definition. -/
def Reduces (v : Values (conductor B) s) (τ : Canonical.Types) (X : Images) : Prop :=
  ∀ F : Domain, SplitField (conductor B) F →
    (NumberField.discr F.K : ZMod p) ≠ 0 → ∀ g : GQ,
      ∃ D : Family s.field F (residue s F (g.toAlgHom.comp (τ F))),
        Evaluates D v (fun u => s.red (Tate.act B.model g (X B F u.1 u.2)))

/-- One exceptional set per curve, chosen before any prime or CM field. -/
def SpecializationAt (B : ShortCurve) (τ : Canonical.Types) (X : Images) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → p.Coprime (conductor B) → 3 < p →
      ∃ v : Values (conductor B) s, Reduces v τ X

abbrev Specialization (τ : Canonical.Types) (X : Images) : Prop :=
  ∀ B, SpecializationAt B τ X

end PrimeTwists.Elliptic
