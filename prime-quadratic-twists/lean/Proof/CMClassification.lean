import SpecialFibre

/-!
# A fixed CM type in the special fibre

The data in this file concern the ring of integers itself and its
individual actions on a supersingular pair, its tangent line and
its cyclic subgroup. There are no lattice coordinates, representatives
of vectors, genus characters or choices of discriminant factors in
the classification.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve NumberField nonZeroDivisors OrderTate
open Matrix Orientations
variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p} {n : ℕ}
    {P : SpecialFibre n s} {F : Domain} {ρ : 𝓞 F.K →+* s.field}

abbrev Typed (P : SpecialFibre n s) (F : Domain) (ρ : 𝓞 F.K →+* s.field) (i : P.I) :=
  {f : 𝓞 F.K →+* (P.endo i).R // (P.tangent i).comp f = ρ}

abbrev Labelling (P : SpecialFibre n s) (F : Domain) (ρ : 𝓞 F.K →+* s.field) :=
  ∀ i, Typed P F ρ i → F.Pic

/-- The action on the cyclic subgroup gives the quotient homomorphism. -/
def packet (c : Labelling P F ρ) (i : P.I) (f : Typed P F ρ i) : Packet n F :=
  ⟨((P.subgroup i).comp f.val).toIntAlgHom, c i f⟩

def planeAction {i : P.I} (f : Typed P F ρ i) (r : ℕ) [Fact r.Prime] (hr : ¬ r ∣ 2*n*p) :
    𝓞 F.K →+* Matrix (Fin 2) (Fin 2) (ZMod r) :=
  (PadicInt.toZMod.mapMatrix.comp ((P.endo i).rep r hr)).comp f.val

/-- The isogeny from the ideal class towards the principal class
commutes with the whole order and scales the pairing by the norm. -/
def PairingMap {i j : P.I} (f : Typed P F ρ i) (g : Typed P F ρ j)
    (r : ℕ) [Fact r.Prime] (hr : ¬ r ∣ 2*n*p) (k : ℕ) : Prop :=
  ∃ v : Plane r →ₗ[ZMod r] Plane r,
    (∀ z x, planeAction g r hr z *ᵥ v x = v (planeAction f r hr z *ᵥ x)) ∧
    ∀ x y, OrderTate.form r (v x) (v y) = (k : ZMod r) * OrderTate.form r x y

/-- The oriented lifting and specialization laws for individual CM
pairs, at one discriminant and one place. The first three fields after
the label identify classes up to conjugacy by a pair automorphism. -/
structure Classification (P : SpecialFibre n s) (F : Domain)
    (ρ : 𝓞 F.K →+* s.field) (X : Packet n F → Tate.Points B.model) where
  lab : Labelling P F ρ
  onto : ∀ u : Packet n F, ∃ i f, packet lab i f = u
  index : ∀ i j f g, packet lab i f = packet lab j g → i = j
  conjugate : ∀ i f g, packet lab i f = packet lab i g ↔
    ∃ u : (P.endo i).Rˣ, ∀ z, f.val z = (u : (P.endo i).R) * g.val z * ↑u⁻¹
  image : ∀ i f, (P.image i).val = s.red (X (packet lab i f))
  isogeny : ∀ I : F.A, (Ideal.absNorm I.val).Coprime
      ((NumberField.discr F.K).natAbs * (2*n)) → (Ideal.absNorm I.val).Coprime p →
    ∀ i j f g, (packet lab i f).1 = (packet lab j g).1 →
      lab i f = ClassGroup.mk0 I → lab j g = 1 →
      ∀ (r : ℕ) [Fact r.Prime] (hr : ¬ r ∣ 2*n*p), r ∣ (NumberField.discr F.K).natAbs →
        PairingMap f g r hr (Ideal.absNorm I.val)

#print axioms packet
#print axioms PairingMap
#print axioms Classification
end PrimeTwists.Canonical
