import GlueCoset

/-! # The integral tensor orbits above one rational tensor -/
noncomputable section
open TwoMarked.Orbit Filter
namespace TwoMarked.Glue

abbrev IntegralOrbit := Quotient (MulAction.orbitRel (G ℤ) (Mat ℤ))
abbrev RationalOrbit := Quotient (MulAction.orbitRel (G ℚ) (Mat ℚ))

def integralOrbit (A : Mat ℤ) : IntegralOrbit := Quotient.mk _ A
def rationalOrbit (B : Mat ℚ) : RationalOrbit := Quotient.mk _ B

theorem integralOrbit_eq {A A' : Mat ℤ} :
    integralOrbit A = integralOrbit A' ↔ ∃ u : G ℤ, u • A' = A :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

theorem rationalOrbit_eq {B B' : Mat ℚ} :
    rationalOrbit B = rationalOrbit B' ↔ ∃ u : G ℚ, u • B' = B :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

abbrev rationalize (A : Mat ℤ) : Mat ℚ := (Int.castRingHom ℚ).mapMatrix A

theorem rationalize_injective : Function.Injective rationalize := by
  intro A B h
  ext i j
  exact Int.cast_injective (α := ℚ) (congrArg (fun m : Mat ℚ => m i j) h)

def forget : IntegralOrbit → RationalOrbit :=
  Quotient.lift (fun A => rationalOrbit (rationalize A)) fun A B he => by
    obtain ⟨u,rfl⟩ := integralOrbit_eq.mp (Quotient.sound he)
    exact rationalOrbit_eq.mpr ⟨G.map (Int.castRingHom ℚ) u,
      (G.map_smul (Int.castRingHom ℚ) u B).symm⟩

@[simp] theorem forget_mk (A : Mat ℤ) :
    forget (integralOrbit A) = rationalOrbit (rationalize A) := rfl

def fibre (B : Mat ℚ) : Set IntegralOrbit := {o | forget o = rationalOrbit B}

theorem fibre_mk {B : Mat ℚ} {A : Mat ℤ} :
    integralOrbit A ∈ fibre B ↔ ∃ g : G ℚ, g • B = rationalize A :=
  rationalOrbit_eq

abbrev atPlace (B : Mat ℚ) (p : Nat.Primes) : Mat (Local p) := (place p).mapMatrix B

theorem integral_atPlace (A : Mat ℤ) (p : Nat.Primes) :
    LocalLift.integral (atPlace (rationalize A) p) := by
  intro i j
  change ‖(((A i j : ℤ) : ℚ) : Local p)‖ ≤ 1
  rw [Rat.cast_intCast]
  exact Padic.norm_int_le_one _

theorem exists_integral (B : Mat ℚ) (h : ∀ p, LocalLift.integral (atPlace B p)) :
    ∃ A : Mat ℤ, rationalize A = B :=
  ⟨Matrix.of (fun i j => (B i j).num), Matrix.ext fun i j =>
    int_of_all_integral _ (fun p => h p i j)⟩

theorem integral_atPlace_cofinite (B : Mat ℚ) :
    ∀ᶠ p in cofinite, LocalLift.integral (atPlace B p) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_integral (B i j)

theorem integral_orbit_iff (A C : Mat ℤ) :
    integralOrbit C = integralOrbit A ↔ ∃ u ∈ Γ, u • rationalize A = rationalize C := by
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := integralOrbit_eq.mp h
    exact ⟨G.map (Int.castRingHom ℚ) v,mem_Γ.mpr ⟨v,rfl⟩,
      (G.map_smul (Int.castRingHom ℚ) v A).symm⟩
  · rintro ⟨g,hg,he⟩
    obtain ⟨u,rfl⟩ := mem_Γ.mp hg
    refine integralOrbit_eq.mpr ⟨u,rationalize_injective ?_⟩
    rwa [rationalize,G.map_smul]

/-- Right cosets correspond to integral tensor orbits precisely when the
rational stabilizer contributes no extra identifications. -/
theorem orbit_iff_coset {B : Mat ℚ}
    (hB : ∀ g : G ℚ, g • B = B → g = 1)
    {u v : G ℚ} {A C : Mat ℤ} (hu : u • B = rationalize A) (hv : v • B = rationalize C) :
    integralOrbit C = integralOrbit A ↔ v * u⁻¹ ∈ Γ := by
  rw [integral_orbit_iff, ← hu, ← hv]
  constructor
  · rintro ⟨w,hw,he⟩
    have hz : v⁻¹ * (w*u) = 1 := hB _ (by rw [mul_smul, mul_smul, he, inv_smul_smul])
    have heq : w = v * u⁻¹ := by
      rw [inv_mul_eq_one.mp hz, mul_inv_cancel_right]
    rwa [← heq]
  · intro h
    exact ⟨v * u⁻¹,h,by rw [mul_smul, inv_smul_smul]⟩

theorem orbit_iff_local {B : Mat ℚ}
    (hB : ∀ g : G ℚ, g • B = B → g = 1)
    {u v : G ℚ} {A C : Mat ℤ} (hu : u • B = rationalize A) (hv : v • B = rationalize C) :
    integralOrbit C = integralOrbit A ↔ ∀ p : Nat.Primes,
      localClass (G.map (place p) u) = localClass (G.map (place p) v) := by
  rw [orbit_iff_coset hB hu hv, local_global]
  simp only [map_mul,map_inv,localClass_eq_iff]

end TwoMarked.Glue
