module

public import PrimeTwists.Projected
public import PrimeTwists.Chebotarev
public import PrimeTwists.Cyclotomic
public import PrimeTwists.Family
public import PrimeTwists.Enlarge

@[expose] public section

/-!
# The precise finite Galois class and the prescribed congruences

A positive modulus describes a finite exceptional set, namely its prime
divisors. This gives a literal class of Frobenius elements, as well as
a quantitative assertion using the ordinary count of rational primes.
-/

namespace PrimeTwists

/-- One conjugacy class in a finite Galois extension of ℚ, with a finite
exceptional set. The class condition includes unramifiedness. -/
def ChebotarevClass (P : ℕ → Prop) : Prop :=
  ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
    let _ : NumberField F := ⟨⟩
    ∃ (g : Gal(F/ℚ)) (S : Finset ℕ),
      ∀ p, Nat.Prime p → InFrobeniusClass g p → p ∉ S → P p

variable {P Q : ℕ → Prop}

theorem ChebotarevClass.mono (h : ChebotarevClass P) (f : ∀ p, Nat.Prime p → P p → Q p) :
    ChebotarevClass Q := by
  obtain ⟨F, g, S, H⟩ := h
  exact ⟨F, g, S, fun p hp hin hout => f p hp (H p hp hin hout)⟩

theorem ChebotarevClass.proportion (h : ChebotarevClass P) : PrimeProportion P := by
  obtain ⟨F, g, S, h⟩ := h
  let : NumberField F := ⟨⟩
  exact ((primeProportion_frobenius g).erase S).mono fun p hp hs => h p hp hs.1 hs.2

theorem OnClass.arithmetic (h : OnClass frob P) : ChebotarevClass P := by
  obtain ⟨M, hM, N, hN, ho, _, g, h⟩ := h
  obtain ⟨F, g', hg'⟩ := exists_frobenius_class N hN ho g
  refine ⟨F, g', M.primeFactors, ?_⟩
  intro p hp hpg hS
  exact h p hp (hp.coprime_iff_not_dvd.mpr (fun hdiv =>
    hS (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hM⟩))) (hg' p hpg)

/-- All signature components arise from the same arithmetic Frobenius.
This does not require enlarging the list of excluded primes. -/
theorem ExtendedClass.arithmetic {M m₀ A ℓ : ℕ} (C : ExtendedClass M m₀ A ℓ) :
    ∃ D : Prescription GQ (UnitSignatures C.Q), D.frob = frob ∧ D.M = C.Q ∧
      ∀ n, D.allowed n ↔ C.allowed n := by
  obtain ⟨χ, hopen, hgood⟩ := cyclotomic_signature C.Q C.Q_pos
  exact ⟨C.prescription χ hopen frob hgood, rfl, rfl, fun _ => Iff.rfl⟩

#print axioms ChebotarevClass.proportion
#print axioms OnClass.arithmetic
#print axioms ExtendedClass.arithmetic
end PrimeTwists
