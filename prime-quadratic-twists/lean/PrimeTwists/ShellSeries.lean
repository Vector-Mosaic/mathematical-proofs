module

public import PrimeTwists.Class
public import PrimeTwists.OrbitCoefficients
public import PrimeTwists.Modular
public import PrimeTwists.LatticeExpansion

@[expose] public section

/-!
# From integer lifts on a shell to a Galois class

Work over the valuation ring of the 2-adic complex numbers. First count
orbits in the quotient ring, then use its additive realization inside
the quotient of the field. The precision parameter belongs to the
chosen cyclic projection. It need not be uniform as this projection varies.
-/

noncomputable section
namespace PrimeTwists
open ComplexAdic

variable {A U : Type} [AddCommGroup A] [CommGroup U] {k a : ℕ}

theorem ShellData.congruence (d : ShellData A U k) (π : A →+ ZMod (2 ^ a))
    (ψ : U →* Rˣ) :
    ((d.coeff π (fun u => (ψ u : R)) : R) : B) -
      (d.c : R) • ∑ β, (ψ (d.coord β) : R) • ((π (d.value β)).val : B) ∈
        filtration.level a := by
  let I : Ideal R := Ideal.span {(2 : R) ^ a}
  let q := Ideal.Quotient.mk I
  let v (β : Labels k) : R := (π (d.value β)).val
  have hv (β : Labels k) : q (v β) = integralInclusion a (π (d.value β)) := by
    refine (integral_lift_iff _ _ _).mpr ?_
    change (filtration.level a).mkQ (R.subtype ((π (d.value β)).val : R)) = _
    rw [map_natCast, lift_val]
  have he : q (d.coeff π (fun u => (ψ u : R))) =
      q ((d.c : R) * ∑ β, (ψ (d.coord β) : R) * v β) := by
    rw [d.map_coeff π q, d.coeff_eq_transform π (integralInclusion a) (integralInclusion_cast a)]
    simp only [map_mul, map_natCast, map_sum, hv, Function.comp_apply]
  have h := (coe_mem_level_iff a _).mpr (Ideal.Quotient.eq.mp he)
  change R.subtype (_ - _) ∈ _ at h
  rw [map_sub, map_mul, map_natCast, map_sum] at h
  simp only [map_mul, v, map_natCast] at h
  change R.subtype (d.coeff π (fun u => (ψ u : R))) - R.subtype (d.c : R) *
    ∑ β, R.subtype (ψ (d.coord β) : R) * ((π (d.value β)).val : B) ∈ filtration.level a
  rw [map_natCast]
  exact h

def fromIntegral : R →+* ℂ := equiv.symm.toRingHom.comp R.subtype

@[simp] theorem fromIntegral_apply (x : R) : embedding (fromIntegral x) = (x : B) :=
  equiv.apply_symm_apply _


open LatticeTheta Module ZLattice
open scoped Pointwise

variable {H : Type} [CommGroup H] {D : Prescription GQ H} {b : ℕ}

/-- Literal ternary data for an integral sequence. The multiplier b
is the absolute value of the fixed discriminant. Only the lattice
conditions and the transformation of the finite weights are inputs. -/
inductive IsTernary (D : Prescription GQ H) (b : ℕ) : (ℕ → R) → Prop where
  | ofFamily {I : Type} [Fintype I] {V : I → Type}
      [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
      [∀ i, FiniteDimensional ℝ (V i)] {N : ∀ i, Submodule ℤ (V i)}
      [∀ i, DiscreteTopology (N i)] [∀ i, IsZLattice ℝ (N i)]
      {l : ℕ} [NeZero l] (hN : ∀ i, IsEven (N i)) (h3 : ∀ i, finrank ℝ (V i) = 3)
      (hl : ∀ p : ℕ, p.Prime → p ∣ l → p ∣ b * D.M)
      (hG : ∀ i (p : ℕ), p.Prime → p ∣ gram (N i) → p ∣ b * D.M)
      (i₀ : I) (hsq : ∀ i, IsSquare ((gram (N i) : ℚ) / gram (N i₀)))
      (eta : DirichletCharacter ℂ l) (w : ∀ i, N i → R) (c : I → R)
      (hw : ∀ i, Periodic ((l : ℝ) • N i) (fun x => fromIntegral (w i x)))
      (hs : ∀ i (d : ℤ), IsCoprime d (↑(b * D.M) : ℤ) → ∀ x,
        fromIntegral (w i (d • x)) = eta d * fromIntegral (w i x)) :
      IsTernary D b (weightedShellCoeff hN w c)

/-- The level of the modular form can have larger prime powers than
the prescription, including at the primes of the fixed multiplier. -/
theorem IsTernary.expansion (hn : NewformInput embedding) (hf : D.frob = frob)
    (hb : 0 < b) (hbM : b ∣ D.M) (h2 : 2 ∣ D.M)
    {F : ℕ → R} (hs : IsTernary D b F) :
    HasExpansion R D (fun n => (F (b*n) : B)) := by
  have hM := lt_trans Nat.zero_lt_one D.big
  let : NeZero (b * D.M) := ⟨(Nat.mul_pos hb hM).ne'⟩
  cases hs with
  | ofFamily hN h3 hl hG i₀ hsq eta w c hw hsc =>
    obtain ⟨hp, hsupp, ξ, W, _, _, hc⟩ := supported_modular_with_expansion
      (m := b*D.M) fromIntegral hN h3 (dvd_mul_of_dvd_right h2 b) hl hG i₀ hsq eta w c hw hsc
    have hdiv := (Nat.exists_dvd_pow_iff hp.ne' hM.ne').mpr (by
      intro p h
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact Nat.mem_primeFactors.mpr ⟨hprime,
        (hprime.dvd_mul.mp ((hsupp p hprime).mp hd)).elim (fun hd' => hd'.trans hbM) id,
        hM.ne'⟩)
    obtain ⟨f,hf'⟩ := hdiv
    have he := (hsupp 2 Nat.prime_two).mpr (dvd_mul_of_dvd_right h2 b)
    have := NeZero.of_pos hp
    refine modular_expansion hn hf hb (e := 1) (by simpa) hf' he W _ ?_
    intro n hn'
    have ho := Nat.coprime_two_right.mp (hn'.1.of_dvd_right h2)
    simpa only [fromIntegral_apply] using
      (thetaMix_of_qExpansion (W := W) fromIntegral embedding hc hb hM (even_iff_two_dvd.mpr h2) ho)


local instance : ContinuousSMul R B := by
  refine ⟨?_⟩
  change Continuous (fun p : R × B => (p.1 : B) * p.2)
  exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd

/-- Only the identification with the literal vector sum uses
squarefreeness. All coefficients used by the Hecke decomposition
come from the same integral lattice series. -/
theorem realizes_of_ternary [Finite U] (hn : NewformInput embedding) (hf : D.frob = frob)
    (hb : 0 < b) (hbM : b ∣ D.M) (h2 : 2 ∣ D.M)
    (d : Shell D → ShellData A U k) (π : A →+ ZMod (2 ^ a))
    (m₀ : Shell D) (β₀ : Labels k)
    (hc : ∀ m, (d m).c = (d m₀).c)
    (flip : Fin k → U) (hi : ∀ i, flip i ^ 2 = 1)
    (hind : ∀ i, flip i ∉ Subgroup.closure (flip '' {j | j ≠ i}))
    (hseed : ∀ β, (d m₀).coord β = (d m₀).coord β₀ *
      ∏ i, if β i = β₀ i then 1 else flip i)
    (Hθ : ∀ ψ : U →* Rˣ, ∃ F : ℕ → R, IsTernary D b F ∧
      ∀ m : Shell D, F (b*m.val) = (d m).coeff π (fun u => (ψ u : R))) :
    Realizes m₀ β₀ (fun m β => π ((d m).value β)) := by
  choose F ht he using Hθ
  let S : OrientedSeries U D filtration a k m₀ β₀ := {
    c := (d m₀).c
    clears := (d m₀).clears
    flip := flip
    involutions := hi
    independent := hind
    coord := fun m => (d m).coord
    seed_orbit := hseed
    z := fun m β => ((π ((d m).value β)).val : B)
    F := fun ψ n => (F ψ (b*n) : B)
    integral := fun ψ _ n _ => (mem_level_zero _).mpr (F ψ (b*n)).property
    coeff := by
      intro ψ _ m
      rw [he ψ m, ← hc m]
      exact (d m).congruence π ψ
    spectral := fun ψ _ _ => (ht ψ).expansion hn hf hb hbM h2
  }
  exact Realizes.ofSeries filtration a S isClosed_level (inclusion a) (inclusion_injective a)
    (fun _ _ => lift_val a _)

#print axioms ShellData.congruence
#print axioms IsTernary.expansion
#print axioms realizes_of_ternary
end PrimeTwists
