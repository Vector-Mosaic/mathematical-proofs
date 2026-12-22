import GlueWeights

/-! # Multiplicities as functions on the orbit sets -/

noncomputable section
open TwoMarked.Orbit TwoMarked.QuarticGap
namespace TwoMarked.Glue

theorem int_atPlace (A : Mat ℤ) (p : Nat.Primes) :
    atPlace (rationalize A) p = (Int.castRingHom (Local p)).mapMatrix A :=
  Matrix.ext fun i j => Rat.cast_intCast (A i j)

def discQ (B : Mat ℚ) := disc (quarticOf B 0)

theorem D_cast (A : Mat ℤ) : (D A : ℚ) = discQ (rationalize A) := by
  change (Int.castRingHom ℚ) (disc (quarticOf A 0)) = _
  rw [map_disc,map_quarticOf]
  rfl

theorem D_eq {A C : Mat ℤ} (h : rationalOrbit (rationalize A) = rationalOrbit (rationalize C)) :
    D A = D C := by
  obtain ⟨u,hu⟩ := rationalOrbit_eq.mp h
  apply Int.cast_injective (α := ℚ)
  rw [D_cast,D_cast,← hu]
  exact (disc_smul u _ 0).symm

theorem mult_eq {A C : Mat ℤ} (h : rationalOrbit (rationalize A) = rationalOrbit (rationalize C)) :
    mult (rationalize A) = mult (rationalize C) := by
  obtain ⟨u,hu⟩ := rationalOrbit_eq.mp h
  rw [← hu]
  exact funext (mult_smul _ _)

theorem support_eq {A C : Mat ℤ} (h : rationalOrbit (rationalize A) =
    rationalOrbit (rationalize C)) : support A = support C := by
  rw [support,support,D_eq h,mult_eq h]

def orbitSupport (o : IntegralOrbit) : Finset ℕ := support o.out
def orbitMult (o : IntegralOrbit) : ℕ → ℕ := mult (rationalize o.out)

@[simp] theorem integralOrbit_out (o : IntegralOrbit) : integralOrbit o.out = o :=
  Quotient.out_eq _

@[simp] theorem rationalOrbit_out (q : RationalOrbit) : rationalOrbit q.out = q :=
  Quotient.out_eq _

theorem forget_out (o : IntegralOrbit) : rationalOrbit (rationalize o.out) = forget o :=
  congrArg forget (Quotient.out_eq o)

theorem orbitSupport_eq {o o' : IntegralOrbit} (he : forget o = forget o') :
    orbitSupport o = orbitSupport o' :=
  support_eq (by rw [forget_out,forget_out,he])

theorem orbitMult_eq {o o' : IntegralOrbit} (he : forget o = forget o') :
    orbitMult o = orbitMult o' :=
  mult_eq (by rw [forget_out,forget_out,he])

@[simp] theorem orbitSupport_mk (A : Mat ℤ) : orbitSupport (integralOrbit A) = support A :=
  support_eq (forget_out (integralOrbit A))

@[simp] theorem orbitMult_mk (A : Mat ℤ) : orbitMult (integralOrbit A) = mult (rationalize A) :=
  mult_eq (forget_out (integralOrbit A))

def Regular (q : RationalOrbit) : Prop := discQ q.out ≠ 0
def Free (q : RationalOrbit) : Prop := ∀ g : G ℚ, g • q.out = q.out → g = 1
def LocallyIntegral (q : RationalOrbit) : Prop :=
  ∀ p : Nat.Primes, (choices (atPlace q.out p)).Nonempty

theorem regular_of {q : RationalOrbit} {B : Mat ℚ} (h : rationalOrbit B = q) :
    Regular q ↔ discQ B ≠ 0 := by
  obtain ⟨u,hg⟩ := rationalOrbit_eq.mp (h.trans (rationalOrbit_out q).symm)
  rw [Regular, ← hg,discQ,discQ, ← disc_smul]

theorem free_of {q : RationalOrbit} {B : Mat ℚ} (h : rationalOrbit B = q) :
    Free q ↔ ∀ g : G ℚ, g • B = B → g = 1 := by
  obtain ⟨u,hg⟩ := rationalOrbit_eq.mp (h.trans (rationalOrbit_out q).symm)
  rw [← hg]
  refine ⟨fun he => trivial_stabilizer_smul he u,fun he => ?_⟩
  have h' := trivial_stabilizer_smul he u⁻¹
  rw [inv_smul_smul] at h'
  exact h'

theorem locallyIntegral_iff (q : RationalOrbit) :
    LocallyIntegral q ↔ ∃ o, forget o = q := by
  rw [LocallyIntegral,← fibre_nonempty_iff,fibre,rationalOrbit_out]
  rfl

theorem local_of {q : RationalOrbit} {B : Mat ℚ} (h : rationalOrbit B = q) :
    LocallyIntegral q ↔ ∀ p : Nat.Primes, (choices (atPlace B p)).Nonempty := by
  rw [locallyIntegral_iff,← fibre_nonempty_iff,fibre,h]
  rfl

theorem regular_int {q : RationalOrbit} {A : Mat ℤ} (h : rationalOrbit (rationalize A) = q) :
    Regular q ↔ D A ≠ 0 := by
  rw [regular_of h,← D_cast, Int.cast_ne_zero]

end TwoMarked.Glue
