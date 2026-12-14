module

public import PrimeTwists.Detection
public import PrimeTwists.Transfer

@[expose] public section

/-!
# From one large oriented point to a positive proportion of primes

All arithmetic at nonsquarefree indices is literal coefficient arithmetic.
The orbit sum formula below is required only for squarefree indices.
To apply the transfer we multiply the whole series by 2^τ. This gives
the same threshold as subtracting τ from the valuation cutoff, including
over ramified fields.
-/

namespace PrimeTwists

variable {G H R B U : Type*} [Group G] [CommGroup H] [TopologicalSpace G]
variable [CommRing R] [TopologicalSpace R] [AddCommGroup B] [Module R B]
variable [CommGroup U]

/-- On the selected coefficients of a theta product, the weight-two expansion
is evaluated by one linear functional on its simultaneous Hecke eigenvalues. -/
def HasExpansion (R : Type*) [CommRing R] [TopologicalSpace R] [Module R B]
    (D : Prescription G H) (F : ℕ → B) : Prop :=
  ∃ (r : ℕ) (E : Spectrum R (Fin r) D) (l : (Fin r → R) →ₗ[R] B),
    (∀ i a b, Continuous (fun g => E.ρ i g a b)) ∧
    (∀ n, D.allowed n → thetaMix D.M F n = l (E.a n))

/-- An integer multiple has the same Hecke spectrum. -/
theorem HasExpansion.scale {D : Prescription G H} {F : ℕ → B}
    (h : HasExpansion R D F) (b : ℕ) : HasExpansion R D (fun n => b • F n) := by
  obtain ⟨r, E, l, hρ, hw⟩ := h
  refine ⟨r, E, b • l, hρ, ?_⟩
  intro n hn
  simp only [LinearMap.smul_apply, ← hw n hn, thetaMix, Finset.smul_sum]

abbrev Shell (D : Prescription G H) := {m : ℕ // D.allowed m ∧ Squarefree m}

abbrev Labels (k : ℕ) := Fin k → Bool

def TwoPrimary (ψ : U →* Rˣ) : Prop := ∃ t : ℕ, ∀ x, ψ x ^ (2 ^ t) = 1

/-- The finite orientations at every squarefree index, the literal Fourier
coefficients for every index, and the congruence relating them. -/
structure OrientedSeries (U : Type*) [CommGroup U] (D : Prescription G H)
    (J : Filtration R B) (t k : ℕ) (m₀ : Shell D) (β₀ : Labels k) where
  c : ℕ
  clears : c ∣ 6
  flip : Fin k → U
  involutions : ∀ i, flip i ^ 2 = 1
  independent : ∀ i, flip i ∉ Subgroup.closure (flip '' {j | j ≠ i})
  coord : Shell D → Labels k → U
  seed_orbit : ∀ β, coord m₀ β = coord m₀ β₀ *
    ∏ i, if β i = β₀ i then 1 else flip i
  z : Shell D → Labels k → B
  F : (U →* Rˣ) → ℕ → B
  integral : ∀ ψ, TwoPrimary ψ → ∀ n, D.allowed n → F ψ n ∈ J.level 0
  coeff : ∀ ψ, TwoPrimary ψ → ∀ m : Shell D,
    F ψ m.val - (c : R) • ∑ β, (ψ (coord m β) : R) • z m β ∈ J.level t
  spectral : ∀ ψ, TwoPrimary ψ → F ψ m₀.val ∉ J.level t → HasExpansion R D (F ψ)

variable [ContinuousAdd R] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
variable [Finite U] [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent U)]
variable {D : Prescription G H} {J : Filtration R B} {t k : ℕ}
variable {m₀ : Shell D} {β₀ : Labels k}

/-- One conjugacy class works for a property of primes. The finite set
excluded is encoded by the positive modulus. -/
def OnClass (frob : ℕ → G) (P : ℕ → Prop) : Prop :=
  ∃ M : ℕ, M ≠ 0 ∧ ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N.FiniteIndex ∧
   ∃ g : G, ∀ p, Nat.Prime p → Nat.Coprime p M →
    (∃ h : G, (h * g * h⁻¹)⁻¹ * frob p ∈ N) → P p

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem OnClass.mono {frob : ℕ → G} {P Q : ℕ → Prop}
    (h : OnClass frob P) (f : ∀ p, Nat.Prime p → P p → Q p) :
    OnClass frob Q := by
  obtain ⟨M, hM, N, hN, ho, hf, g, h⟩ := h
  exact ⟨M, hM, N, hN, ho, hf, g, fun p hp hc e => f p hp (h p hp hc e)⟩

/-- This conclusion requires one seed, the squarefree failure bound and the
displayed arithmetic data. The chosen character is common to all the primes. -/
theorem OrientedSeries.prime_class (A : OrientedSeries U D J t k m₀ β₀)
    (hclosed : ∀ l, IsClosed (J.level l : Set B))
    (τ b : ℕ) (large : τ + k + 1 < b)
    (horder : 2 ^ b ∣ addOrderOf ((J.level t).mkQ (A.z m₀ β₀)))
    (P : Shell D → Prop)
    (hfail : ∀ m, ¬P m → ∀ β, (2 ^ τ : ℕ) • A.z m β ∈ J.level t) :
    OnClass D.frob (fun p => ∃ h : D.allowed p ∧ Squarefree p, P ⟨p, h⟩) := by
  classical
  obtain ⟨ψ, htwo, hseed, hsmall⟩ :=
    Detection.exists_character_detector (J.level t)
      (fun ψ (m : Shell D) => A.F ψ m.val) A.z A.coord m₀ β₀ (fun m => ¬P m)
      id Function.injective_id A.flip A.involutions A.independent A.seed_orbit
      τ b A.c A.clears A.coeff hfail horder (by simpa using large)
  have hout : A.F ψ m₀.val ∉ J.level t := fun hh =>
    hseed ((J.level t).toAddSubmonoid.nsmul_mem hh _)
  obtain ⟨r, E, l, hρ, hw⟩ := (A.spectral ψ htwo hout).scale (2 ^ τ)
  obtain ⟨j, hj, _, N, hN, ho, hf, g, hpr⟩ := transfer_class E hρ J hclosed _ l
    (fun n hn => (J.level 0).toAddSubmonoid.nsmul_mem (A.integral ψ htwo n hn) _) hw
    t ⟨m₀.val, m₀.property.1, hseed⟩
  refine ⟨D.M, (Nat.zero_lt_of_lt D.big).ne', N, hN, ho, hf, g, ?_⟩
  intro p hp hc he
  obtain ⟨ha, hlarge⟩ := hpr p hp ⟨hc, he⟩
  refine ⟨⟨ha, hp.squarefree⟩, ?_⟩
  exact by_contra fun h => hlarge (J.anti hj (hsmall ⟨p, ha, hp.squarefree⟩ h))

#print axioms HasExpansion.scale
#print axioms OnClass.mono
#print axioms OrientedSeries.prime_class
end PrimeTwists
