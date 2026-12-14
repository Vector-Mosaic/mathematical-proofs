import ECPair
import TypedReduction

/-!
# The geometric input on the ordinary class group

Fix a finite list of supersingular pairs and the images of those pairs
on the reduced target curve. The CM lifting theorem identifies the
oriented embeddings at a fixed type with the individual Heegner pairs.
The only compatibility with changing an ideal class we use is the
existence of the actual isogeny induced by an integral ideal.

In particular, neither a quaternion lattice, matrices at auxiliary primes,
nor a numerical statement about the sum over a genus is part of this input.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}
  {F : Domain} {ρ : 𝓞 F.K →+* s.field}

/-- An integral CM action on a pair with the indicated differential. -/
abbrev Action (P : FibreList n s) (F : Domain) (ρ : 𝓞 F.K →+* s.field) (i : P.I) :=
  {a : 𝓞 F.K →+* (P.pair i).R // (P.pair i).differential.comp a = ρ}

abbrev Labels (P : FibreList n s) (F : Domain) (ρ : 𝓞 F.K →+* s.field) :=
  ∀ i : P.I, Action P F ρ i → F.Pic

variable {P : FibreList n s}

def label (L : Labels P F ρ) (i : P.I) (f : Action P F ρ i) : Packet n F :=
  ⟨((P.pair i).onLevel.comp f.val).toIntAlgHom, L i f⟩

/-- Genuine CM-linear isogeny of the given degree. -/
def Related {i j : P.I} (f : Action P F ρ i) (g : Action P F ρ j) (k : ℕ) : Prop :=
  ∃ φ : Isogeny (P.pair i).W.toAffine (P.pair j).W.toAffine,
    φ.degree = k ∧ ∀ z : 𝓞 F.K,
      (g.val z).val.comp (Isogeny.Hom.ofIsogeny φ) =
        (Isogeny.Hom.ofIsogeny φ).comp (f.val z).val

/-- Specialization at the fixed place. We use the ideal convention
in which the source lattice is the ideal itself. The inclusion of
the ideal into the full ring gives the map to the principal class. -/
structure Lifting (P : FibreList n s) (F : Domain)
    (ρ : 𝓞 F.K →+* s.field) (X : Packet n F → Tate.Points B.model) where
  lab : Labels P F ρ
  onto : ∀ u : Packet n F, ∃ i f, label lab i f = u
  index : ∀ i j f g, label lab i f = label lab j g → i = j
  same : ∀ i f g, label lab i f = label lab i g ↔
    ∃ u : (P.pair i).Rˣ, ∀ z, f.val z = (u : (P.pair i).R) * g.val z * ↑u⁻¹
  specializes : ∀ i f, (P.image i).val = s.red (X (label lab i f))
  ideal : ∀ I : F.A, (Ideal.absNorm I.val).Coprime
      ((NumberField.discr F.K).natAbs * (2*n)) → (Ideal.absNorm I.val).Coprime p →
    ∀ i j f g, (label lab i f).1 = (label lab j g).1 →
      lab i f = ClassGroup.mk0 I → lab j g = 1 →
        Related f g (Ideal.absNorm I.val)

/-- The inert-prime input stated with curves, points, endomorphisms
and isogenies. The choice of the list precedes the quadratic field
and the level quotient. -/
def InertAt (B : ShortCurve) (τ : Canonical.Types) (X : Images) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → p.Coprime (conductor B) → 3 < p →
    ∃ P : FibreList (conductor B) s, Nonempty P.I ∧ ∀ F : Domain, SplitField (conductor B) F →
      legendreSym p (NumberField.discr F.K) = -1 →
      Nonempty (Lifting P F (residue s F (τ F)) (fun u => X B F u.1 u.2))

end PrimeTwists.Elliptic
