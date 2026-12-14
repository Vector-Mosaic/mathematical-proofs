module

public import Mathlib

@[expose] public section

/-!
# Detecting a seed by one character

Arguments for the orientation sum in §5. An orientation is indexed by `H`
after choosing a base point separately in each fibre. The input `z m β`
is the complete oriented sum. No bound is imposed on the order of a
single geometric summand. All identities are integral, even at 2.
-/

namespace PrimeTwists.Detection

open Finset

variable {R B C H X M I U : Type*} [CommRing R]

section Characters

variable [Fintype I] [CommGroup U] [Finite U]
variable [IsDomain R] [HasEnoughRootsOfUnity R (Monoid.exponent U)]

/-- Choose ambient characters of 2-power order realizing every pattern of
signs on independent coordinate involutions. It suffices to work over a
coefficient domain containing the roots of unity of the exponent of `U`.
Raising every character to the odd part of the group order removes its odd
part without changing any of the signs. -/
theorem extend_signs (flip : I → U) (hinvol : ∀ i, flip i ^ 2 = 1)
    (hind : ∀ i, flip i ∉ Subgroup.closure (flip '' {j | j ≠ i})) :
    ∃ (ψ : (I → Bool) → U →* Rˣ) (t : ℕ),
      (∀ χ i, (ψ χ (flip i) : R) = if χ i then -1 else 1) ∧
      ∀ χ x, ψ χ x ^ (2 ^ t) = 1 := by
  have hsingle (i : I) : ∃ φ : U →* Rˣ,
      (φ (flip i) : R) = -1 ∧ ∀ j, j ≠ i → φ (flip j) = 1 := by
    have hn := mt (CommGroup.forall_monoidHom_apply_eq_one_iff R
      (Subgroup.closure (flip '' {j | j ≠ i})) (flip i)).mp (hind i)
    push Not at hn
    obtain ⟨φ, hker, hnon⟩ := hn
    refine ⟨φ, ?_, fun j hj => hker _ (Subgroup.subset_closure ⟨j, hj, rfl⟩)⟩
    have he := congrArg Units.val (map_pow φ (flip i) 2).symm
    have hs : (φ (flip i) : R) ^ 2 = 1 := by simpa [hinvol] using he
    exact (sq_eq_one_iff.mp hs).resolve_left fun h => hnon (Units.ext h)
  choose φ hneg hker using hsingle
  obtain ⟨t, d, hd, hcard⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α := U)).ne'
  let base : (I → Bool) → U →* Rˣ := fun χ => ∏ j, if χ j then φ j else 1
  refine ⟨fun χ => (base χ) ^ d, t, ?_, ?_⟩
  · intro χ i
    have hbase : base χ (flip i) = (if χ i then φ i else 1) (flip i) := by
      dsimp [base]
      rw [MonoidHom.finsetProd_apply]
      refine prod_eq_single i ?_ (by simp)
      intro j _ hji
      split
      · exact hker j i hji.symm
      · rfl
    rw [MonoidHom.pow_apply, hbase, Units.val_pow_eq_pow_val]
    split
    · rw [hneg, hd.neg_one_pow]
    · simp
  · intro χ x
    rw [MonoidHom.pow_apply, ← pow_mul', ← hcard, ← map_pow, pow_card_eq_one', map_one]

end Characters

section Inversion

variable [Fintype I] [DecidableEq I] [DecidableEq H]

/-- The Walsh sum over the independent sign choices isolates one orientation.
This uses no division by two or cancellation by a nonunit. -/
theorem sign_sum (bits : H → I → Bool) (hinj : Function.Injective bits)
    (β₀ β : H) :
    (∑ χ : I → Bool, ∏ i, if χ i then
      (if bits β i = bits β₀ i then (1 : R) else -1) else 1) =
      if β = β₀ then (2 : R) ^ Fintype.card I else 0 := by
  let g : I → Bool → R := fun i j =>
    if j then (if bits β i = bits β₀ i then 1 else -1) else 1
  change (∑ χ : I → Bool, ∏ i, g i (χ i)) = _
  rw [← Fintype.prod_sum g]
  by_cases heq : β = β₀
  · subst β
    simp [g, one_add_one_eq_two]
  · rw [ite_eq_right heq]
    obtain ⟨i, hi⟩ : ∃ i, bits β i ≠ bits β₀ i := by
      by_contra! he
      exact heq (hinj (funext he))
    exact prod_eq_zero (mem_univ i) (by simp [g, hi])

/-- Characters on the ambient group need only restrict correctly to the
coordinate flips. We use the inverse of their value at the chosen orientation.
No multiplicativity in the choice of extension is needed. -/
theorem orientation_orthogonality [CommGroup U]
    (bits : H → I → Bool) (hinj : Function.Injective bits)
    (coord : H → U) (flip : I → U) (β₀ : H)
    (horbit : ∀ β, coord β = coord β₀ *
      ∏ i, if bits β i = bits β₀ i then 1 else flip i)
    (ψ : (I → Bool) → U →* Rˣ)
    (hext : ∀ χ i, (ψ χ (flip i) : R) = if χ i then -1 else 1)
    (β : H) :
    (∑ χ : I → Bool, ((ψ χ (coord β₀))⁻¹ : Rˣ).val * (ψ χ (coord β) : R)) =
      if β = β₀ then (2 : R) ^ Fintype.card I else 0 := by
  rw [← sign_sum bits hinj β₀ β]
  refine sum_congr rfl fun χ _ => ?_
  rw [horbit β, map_mul, Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
  let φ : U →* R := (Units.coeHom R).comp (ψ χ)
  change φ (∏ i, if bits β i = bits β₀ i then 1 else flip i) = _
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases heq : bits β i = bits β₀ i
  · simp [heq]
  · rw [ite_eq_right heq, ite_eq_right heq]
    exact hext χ i

end Inversion

section Detector

variable [Fintype H] [DecidableEq H] [Fintype X]
variable [AddCommGroup B] [Module R B]

/-- Inversion for coefficients known only modulo a submodule. -/
theorem inversion_mod (J : Submodule R B) (f : X → B) (z : H → B)
    (ψ : X → H → R) (v : X → R) (c : R) (β₀ : H) (k : ℕ)
    (horth : ∀ β, ∑ χ, v χ * ψ χ β = if β = β₀ then (2 : R) ^ k else 0)
    (hcoeff : ∀ χ, f χ - c • ∑ β, ψ χ β • z β ∈ J) :
    (∑ χ, v χ • f χ) - (c * (2 : R) ^ k) • z β₀ ∈ J := by
  have hsum : (∑ χ, v χ • (c • ∑ β, ψ χ β • z β)) =
      (c * (2 : R) ^ k) • z β₀ := by
    calc
      _ = c • ∑ β, (∑ χ, v χ * ψ χ β) • z β := by
        simp only [sum_smul]
        rw [sum_comm (s := (univ : Finset H)), smul_sum]
        refine sum_congr rfl fun χ _ => ?_
        rw [smul_comm (v χ) c, smul_sum (r := v χ)]
        simp only [smul_smul]
      _ = _ := by simp only [horth, ite_smul, zero_smul, Fintype.sum_ite_eq', smul_smul]
  rw [← hsum, ← sum_sub_distrib]
  exact J.sum_mem fun χ _ => by
    rw [← smul_sub]
    exact J.smul_mem _ (hcoeff χ)

/-- A single character detects the seed and excludes every failure. -/
theorem exists_detector (J : Submodule R B) (F : X → M → B) (z : M → H → B)
    (ψ : X → M → H → R) (v : X → R) (c : R) (m₀ : M) (β₀ : H) (fails : M → Prop)
    (k : ℕ)
    (horth : ∀ β, ∑ χ, v χ * ψ χ m₀ β = if β = β₀ then (2 : R) ^ k else 0)
    (hcoeff : ∀ χ m, F χ m - c • ∑ β, ψ χ m β • z m β ∈ J)
    (hfail : ∀ m, fails m → ∀ β, z m β ∈ J)
    (hseed : (c * (2 : R) ^ k) • z m₀ β₀ ∉ J) :
    ∃ χ, F χ m₀ ∉ J ∧ ∀ m, fails m → F χ m ∈ J := by
  have hdetect : ∃ χ, F χ m₀ ∉ J := by
    by_contra! h
    have hall := J.sum_mem (t := univ) fun χ _ => J.smul_mem (v χ) (h χ)
    exact hseed ((J.sub_mem_iff_right hall).mp
      (inversion_mod J (fun χ => F χ m₀) (z m₀) (fun χ => ψ χ m₀)
        v c β₀ k horth (fun χ => hcoeff χ m₀)))
  obtain ⟨χ, hχ⟩ := hdetect
  refine ⟨χ, hχ, fun m hm => ?_⟩
  apply (J.sub_mem_iff_left _).mp (hcoeff χ m)
  exact J.smul_mem _ (J.sum_mem fun β _ => J.smul_mem _ (hfail m hm β))

end Detector

section Precision

variable [AddCommGroup B] [Module R B] [AddCommGroup C]

/-- An element of sufficiently large 2-power order survives both the
orientation sum and the denominator clearing factor dividing 6. -/
theorem seed_survives (J : Submodule R B) (π : B →+ C) (y : B) (τ k b c : ℕ)
    (hthresh : ∀ x ∈ J, (2 ^ τ : ℕ) • π x = 0)
    (horder : 2 ^ b ∣ addOrderOf (π y)) (hlarge : τ + k + 1 < b)
    (hfactor : c ∣ 6) : ((c : R) * (2 : R) ^ k) • y ∉ J := by
  intro h
  have ht := hthresh _ h
  have hcast : (c : R) * (2 : R) ^ k = ((c * 2 ^ k : ℕ) : R) := by simp
  rw [hcast, Nat.cast_smul_eq_nsmul, map_nsmul, smul_smul] at ht
  have hd : 2 ^ (τ + k + 2) ∣ (2 ^ τ : ℕ) * (c * 2 ^ k) :=
    dvd_trans (Nat.pow_dvd_pow _ hlarge)
      (dvd_trans horder (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht))
  rw [pow_add, show 2 ^ τ * (c * 2 ^ k) = 2 ^ (τ + k) * c by rw [pow_add]; ring] at hd
  have hfour : 4 ∣ c := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  exact (by decide : ¬ (4 : ℕ) ∣ 6) (dvd_trans hfour hfactor)

end Precision

section Oriented

variable [AddCommGroup B] [Module R B] [CommGroup U]
variable [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

/-- Character separation with the complete precision budget. Take `D` to be
the original modulus, for example the multiples of 2^a. The relaxed threshold
is the preimage of `D` under multiplication by 2^τ. The rank condition enters
only via the order of the distinguished sum and the annihilation of complete
orientation sums on failures. -/
theorem exists_oriented_detector
    (D : Submodule R B) (F : (I → Bool) → M → B) (z : M → H → B)
    (coord : M → H → U) (m₀ : M) (β₀ : H) (fails : M → Prop)
    (bits : H → I → Bool) (hinj : Function.Injective bits) (flip : I → U)
    (horbit : ∀ β, coord m₀ β = coord m₀ β₀ *
      ∏ i, if bits β i = bits β₀ i then 1 else flip i)
    (ψ : (I → Bool) → U →* Rˣ)
    (hext : ∀ χ i, (ψ χ (flip i) : R) = if χ i then -1 else 1)
    (τ b c : ℕ) (hfactor : c ∣ 6)
    (hcoeff : ∀ χ m, F χ m - (c : R) • ∑ β, (ψ χ (coord m β) : R) • z m β ∈ D)
    (hfail : ∀ m, fails m → ∀ β, (2 ^ τ : ℕ) • z m β ∈ D)
    (horder : 2 ^ b ∣ addOrderOf (D.mkQ (z m₀ β₀)))
    (hlarge : τ + Fintype.card I + 1 < b) :
    ∃ χ, (2 ^ τ : ℕ) • F χ m₀ ∉ D ∧ ∀ m, fails m → (2 ^ τ : ℕ) • F χ m ∈ D := by
  let J := D.comap ((2 ^ τ : ℕ) • (LinearMap.id : B →ₗ[R] B))
  have hthreshold (x : B) (hx : x ∈ J) :
      (2 ^ τ : ℕ) • D.mkQ.toAddMonoidHom x = 0 := by
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero D).mpr hx
  have hs := seed_survives J D.mkQ.toAddMonoidHom (z m₀ β₀) τ (Fintype.card I) b c
    hthreshold horder hlarge hfactor
  refine exists_detector J F z (fun χ m β => (ψ χ (coord m β) : R))
    (fun χ => ((ψ χ (coord m₀ β₀))⁻¹ : Rˣ).val) c m₀ β₀ fails (Fintype.card I)
    (orientation_orthogonality bits hinj (coord m₀) flip β₀ horbit ψ hext)
    ?_ hfail hs
  intro χ m
  exact D.toAddSubmonoid.nsmul_mem (hcoeff χ m) (2 ^ τ : ℕ)

/-- Put the extension, inversion and order calculations together. For this
version, the coefficient formula is only needed for characters of 2-power
order. Each element in the quotient gives its *additive* order. -/
theorem exists_character_detector [Finite U] [IsDomain R]
    [HasEnoughRootsOfUnity R (Monoid.exponent U)]
    (D : Submodule R B) (F : (U →* Rˣ) → M → B) (z : M → H → B)
    (coord : M → H → U) (m₀ : M) (β₀ : H) (fails : M → Prop)
    (bits : H → I → Bool) (hinj : Function.Injective bits) (flip : I → U)
    (hinvol : ∀ i, flip i ^ 2 = 1)
    (hind : ∀ i, flip i ∉ Subgroup.closure (flip '' {j | j ≠ i}))
    (horbit : ∀ β, coord m₀ β = coord m₀ β₀ *
      ∏ i, if bits β i = bits β₀ i then 1 else flip i)
    (τ b c : ℕ) (hfactor : c ∣ 6)
    (hcoeff : ∀ (ψ : U →* Rˣ), (∃ t : ℕ, ∀ x, ψ x ^ (2 ^ t) = 1) →
      ∀ m, F ψ m - (c : R) • ∑ β, (ψ (coord m β) : R) • z m β ∈ D)
    (hfail : ∀ m, fails m → ∀ β, (2 ^ τ : ℕ) • z m β ∈ D)
    (horder : 2 ^ b ∣ addOrderOf (D.mkQ (z m₀ β₀)))
    (hlarge : τ + Fintype.card I + 1 < b) :
    ∃ ψ : U →* Rˣ, (∃ t : ℕ, ∀ x, ψ x ^ (2 ^ t) = 1) ∧
      (2 ^ τ : ℕ) • F ψ m₀ ∉ D ∧ ∀ m, fails m → (2 ^ τ : ℕ) • F ψ m ∈ D := by
  obtain ⟨ψ, t, hext, hpow⟩ := extend_signs (R := R) flip hinvol hind
  obtain ⟨χ, hseed, hbad⟩ := exists_oriented_detector D (fun χ => F (ψ χ)) z coord
    m₀ β₀ fails bits hinj flip horbit ψ hext τ b c hfactor
    (fun χ => hcoeff (ψ χ) ⟨t, hpow χ⟩) hfail horder hlarge
  exact ⟨ψ χ, ⟨t, hpow χ⟩, hseed, hbad⟩

end Oriented

#print axioms extend_signs
#print axioms orientation_orthogonality
#print axioms exists_detector
#print axioms seed_survives
#print axioms exists_oriented_detector
#print axioms exists_character_detector

end PrimeTwists.Detection

