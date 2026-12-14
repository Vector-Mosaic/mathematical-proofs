module

public import PrimeTwists.Geometry

@[expose] public section

/-!
# The geometric inputs, independent of analytic ranks

A collection specifies which algebraic class sums occur. The hypotheses
ask for their existence and an integral model of their reduction at
inert primes. No height identity or assertion about nontorsion is built
into the collection. For each compatible index, the local conditions at
the level and at the reduction prime are given explicitly.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve

/-- A factorization of an odd fundamental discriminant with all
conductor primes split. -/
structure HeegnerPair (n : ℕ) (D d : ℤ) : Prop where
  big : 2 < D.natAbs
  other : 1 < d.natAbs
  fixed : Squarefree D
  varying : Squarefree d
  modD : D ≡ 1 [ZMOD 4]
  modd : d ≡ 1 [ZMOD 4]
  cop : D.natAbs.Coprime d.natAbs
  imag : D * d < -4
  split : localClass n.primeFactors 1 (D*d)

/-- Membership means that these data come from a common choice of
modular parametrization and CM class images with some level ideal. -/
abbrev CMCollection :=
  ∀ (B : ShortCurve) (D d : ℤ), ClassPoint B D d → Prop

variable {n : ℕ} {δ d : ℤ} {H : Type} [CommGroup H]

/-- Conditions on the whole norm family. The tests of splitting and
inertness include nonsquarefree indices. -/
structure CMWindow (n : ℕ) (δ : ℤ) (ε : ℤˣ) (p : ℕ) [Fact p.Prime]
    (D : Prescription GQ H) : Prop where
  eight : 8 ∣ D.M
  fixed : δ.natAbs ∣ D.M
  reduction : p ∣ D.M
  level : n.primeFactors ⊆ D.M.primeFactors
  split : ∀ m, D.allowed m → localClass n.primeFactors 1 (-(δ.natAbs:ℤ) * m)
  inert : ∀ m, D.allowed m → legendreSym p (-(δ.natAbs:ℤ) * m) = -1
  pair : ∀ m : Shell D, HeegnerPair n δ ((ε : ℤ) * m.val)

/-- CM existence, reciprocity on the individual images, the lifting
correspondence, and the local models of the supersingular lattices.
The exceptional primes may depend on the initial CM choice. -/
structure CMInput (N : ShortCurve → ℕ) (C : CMCollection) : Prop where
  seed : ∀ (B : ShortCurve) (δ d : ℤ), HeegnerPair (N B) δ d →
    ∃ Y : ClassPoint B δ d, C B δ d Y
  lifts : ∀ (B : ShortCurve) (δ d : ℤ), HeegnerPair (N B) δ d →
    ∀ Y : ClassPoint B δ d, C B δ d Y →
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime (N B) → 3 < p →
      ∀ {H : Type} [CommGroup H] (D : Prescription GQ H) (ε : ℤˣ)
        (W : CMWindow (N B) δ ε p D) (n₀ : Shell D), (ε : ℤ) * n₀.val = d →
      ∃ Z : Geometry D δ (fun m => (ε : ℤ) * m.val) s
          ((N B).primeFactors.card + 1)
          (Int.squarefree_natAbs.mpr (W.pair n₀).fixed) W.fixed,
        (∀ n β, C B δ ((ε : ℤ) * n.val) (Z.Y n β)) ∧
        ∃ β₀, (Z.Y n₀ β₀).point = Y.point

namespace PairedFamily
variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ}
  {E : ShortCurve} {M : ℕ} {a : ℤ} (P : PairedFamily N w L E M a) {m : ℕ}

theorem pair (hm : 1 < m) (hs : Squarefree m) (hc : m.Coprime M)
    (hcD : P.D.natAbs.Coprime m) (hr : localClass M.primeFactors a m) :
    HeegnerPair (N P.B) P.D (P.d m) := by
  refine ⟨(by decide : 2 < 4).trans P.D_large, ?_, P.D_squarefree, P.d_squarefree hs, P.D_mod, P.d_mod hr,
    ?_, P.Δ_lt (by omega), P.split_at_conductor hc hr⟩ <;> rwa [P.d_abs]

theorem seed_pair : HeegnerPair (N P.B) P.D (P.d P.m₀) :=
  P.pair P.large P.squarefree P.coprime P.D_seed P.localSeed

theorem window {p : ℕ} [Fact p.Prime] (C : ExtendedClass M P.m₀ P.D.natAbs p)
    (hi : legendreSym p (P.Δ P.m₀) = -1) (D : Prescription GQ H)
    (hM : D.M = C.Q) (ha : ∀ n, D.allowed n ↔ C.allowed n) :
    CMWindow (N P.B) P.D P.ε p D := by
  refine ⟨by rw [hM]; exact C.eight_dvd_Q, by rw [hM]; exact C.A_dvd_Q,
    by rw [hM]; exact C.ell_dvd_Q, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact P.hN.trans (Nat.primeFactors_mono C.M_dvd_Q C.Q_pos.ne')
  · intro m hm
    rw [← P.Δ_eq]
    have h := (ha m).mp hm
    exact P.split_at_conductor (C.coprime_M h) (P.localSeed.trans (C.local_of_allowed h))
  · intro m hm
    rw [P.Δ_eq] at hi
    exact C.inert ((ha m).mp hm) hi
  · intro m
    have h := (ha _).mp m.property.1
    exact P.pair (C.gt_one h) m.property.2 (C.coprime_M h) (C.coprime_A h).symm
      (P.localSeed.trans (C.local_of_allowed h))

end PairedFamily

#print axioms PairedFamily.seed_pair
#print axioms PairedFamily.window
end PrimeTwists
