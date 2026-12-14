module

public import PrimeTwists.OrientedTransfer
public import PrimeTwists.Projection
public import PrimeTwists.Kummer

@[expose] public section

/-!
# Projection from the finite reduction and propagation of nontorsion

The group of rational points need not be the same for two different
indices. The two reductions have different purposes. At the auxiliary
prime q one needs injectivity only on 2-power torsion. At ℓ the entire
point is reduced, then projected to one cyclic coordinate.
-/

namespace PrimeTwists

/-- The information needed at one oriented index. The sign allows for
a common choice of reference for the Weil-pairing exponents. -/
structure Reductions (A T : Type) [AddCommGroup A] [AddCommGroup T] where
  Y : Type
  [group : AddCommGroup Y]
  point : Y
  fixed : Y →+ T
  faithful : ∀ y : Y, ∀ n : ℕ, (2 ^ n : ℕ) • y = 0 → fixed y = 0 → y = 0
  reduce : Y →+ A
  value : A
  signed : value = reduce point ∨ value = -reduce point

attribute [instance] Reductions.group

variable {A T : Type} [AddCommGroup A] [AddCommGroup T]

def Reductions.infinite (z : Reductions A T) : Prop := addOrderOf z.point = 0

theorem Reductions.order (z : Reductions A T) :
    addOrderOf z.value = addOrderOf (z.reduce z.point) := by
  rcases z.signed with h | h <;> simp [h]

theorem Reductions.cutoff [Finite T] {a : ℕ} (z : Reductions A T) (h : ¬z.infinite)
    (φ : A →+ ZMod (2 ^ a)) :
    (2 ^ (Nat.card T).factorization 2 : ℕ) • φ z.value = 0 :=
  Kummer.failure_projection z.fixed z.faithful z.reduce φ h z.signed

variable {G H : Type} [Group G] [TopologicalSpace G] [CommGroup H]
variable {D : Prescription G H} {k : ℕ}

/-- Explicit input at a chosen projection. The coefficient field, its
valuation ring and the spectral data may be chosen after the projection.
The input makes no statement about the sizes of these coefficients. -/
inductive Realizes {a : ℕ} (m₀ : Shell D) (β₀ : Labels k)
    (v : Shell D → Labels k → ZMod (2 ^ a)) : Prop where
  | ofSeries {R B U : Type} [CommRing R] [TopologicalSpace R] [ContinuousAdd R]
      [AddCommGroup B] [Module R B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul R B]
      [CommGroup U] [Finite U] [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent U)]
      (J : Filtration R B) (t : ℕ) (F : OrientedSeries U D J t k m₀ β₀)
      (closed : ∀ j, IsClosed (J.level j : Set B))
      (i : ZMod (2 ^ a) →+ (B ⧸ J.level t))
      (inj : Function.Injective i)
      (lift : ∀ m β, (J.level t).mkQ (F.z m β) = i (v m β)) :
      Realizes m₀ β₀ v

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]

/-- If the seed survives projection, simultaneous vanishing at all
orientations fails throughout one class in a finite quotient. -/
theorem Realizes.propagate {m₀ : Shell D} {β₀ : Labels k} {a : ℕ}
    {v : Shell D → Labels k → ZMod (2 ^ a)}
    (data : Realizes m₀ β₀ v) (τ b : ℕ) (hb : τ + k + 1 < b)
    (hseed : 2 ^ b ∣ addOrderOf (v m₀ β₀)) (P : Shell D → Prop)
    (hfail : ∀ m, ¬P m → ∀ β, (2 ^ τ : ℕ) • v m β = 0) :
    OnClass D.frob (fun p => ∃ h : D.allowed p ∧ Squarefree p, P ⟨p,h⟩) := by
  cases data with
  | ofSeries J t F closed i inj lift =>
    refine F.prime_class closed τ b hb ?_ P ?_
    · rwa [lift, addOrderOf_injective i inj]
    · intro m hm β
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul,
        lift, ← map_nsmul, hfail m hm β, map_zero]

/-- One class in a finite quotient on which at least one point is
nontorsion. The hypothesis about the seed concerns only one reduction. -/
theorem nontorsion_class [Finite A] [Finite T]
    (z : Shell D → Labels k → Reductions A T) (m₀ : Shell D) (β₀ : Labels k)
    (large : (Nat.card T).factorization 2 + k + 1 <
      (addOrderOf ((z m₀ β₀).reduce (z m₀ β₀).point)).factorization 2)
    (series : ∀ a : ℕ, ∀ φ : A →+ ZMod (2 ^ a),
      Realizes m₀ β₀ (fun m β => φ (z m β).value)) :
    OnClass D.frob fun p => ∃ h : D.allowed p ∧ Squarefree p,
      ∃ β, (z ⟨p,h⟩ β).infinite := by
  rw [← Reductions.order] at large
  let b := (addOrderOf (z m₀ β₀).value).factorization 2
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) large
  obtain ⟨a, _, φ, hφ⟩ := cyclic_projection (z m₀ β₀).value b hb
    (Nat.ordProj_dvd _ _)
  refine (series a φ).propagate _ b large hφ (fun m => ∃ β, (z m β).infinite) ?_
  exact fun m hm β => (z m β).cutoff (fun h => hm ⟨β,h⟩) φ

#print axioms Reductions.order
#print axioms Reductions.cutoff
#print axioms Realizes.propagate
#print axioms nontorsion_class
end PrimeTwists
