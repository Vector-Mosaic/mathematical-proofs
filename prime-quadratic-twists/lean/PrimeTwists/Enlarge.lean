module

public import PrimeTwists.Residues
public import PrimeTwists.Silverman
public import PrimeTwists.Spectrum

@[expose] public section

/-!
# Enlarging the local prescription

The seed remains allowed after adjoining the support of A, the inert prime ℓ,
and one additional odd prime where the seed is a nonsquare. We use reduction
to divisors of the modulus throughout, including at repeated prime factors.
-/

namespace PrimeTwists

/-- A square multiplier modulo N is still a square multiplier modulo every divisor. -/
theorem residueSig_of_dvd {M N a b : ℕ} [NeZero M] [NeZero N] (hd : M ∣ N)
    (ha : a.Coprime N) (hb : b.Coprime N) (h : residueSig N a = residueSig N b) :
    residueSig M a = residueSig M b := by
  obtain ⟨u, hu, he⟩ := (residueSig_eq_iff_nat ha hb).mp h
  exact (residueSig_eq_iff_nat (ha.of_dvd_right hd) (hb.of_dvd_right hd)).mpr
    ⟨u, hu.of_dvd_right hd, he.of_dvd hd⟩

/-- The explicit local tests follow for every modulus divisible by eight. -/
theorem residueSig_localClass {M a b : ℕ} [NeZero M] (h8 : 8 ∣ M)
    (ha : a.Coprime M) (hb : b.Coprime M) (h : residueSig M a = residueSig M b) :
    localClass M.primeFactors b a := by
  have he : a ≡ b [MOD 8] :=
    (residueSig_eight (ha.of_dvd_right h8) (hb.of_dvd_right h8)).mp
      (residueSig_of_dvd h8 ha hb h)
  refine ⟨Int.natCast_modEq_iff.mpr he, ?_⟩
  intro p hp hprime
  have : Fact p.Prime := ⟨hprime⟩
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact (residueSig_prime (ha.of_dvd_right hd) (hb.of_dvd_right hd)).mp
    (residueSig_of_dvd hd ha hb h)

/-- The extra prime r and its properties, together with the arithmetic assumptions
on the original modulus, seed and auxiliary data. -/
structure ExtendedClass (M m₀ A ℓ : ℕ) where
  M_pos : 0 < M
  eight : 8 ∣ M
  A_pos : 0 < A
  ell_prime : ℓ.Prime
  ell_odd : Odd ℓ
  seed_gt : 1 < m₀
  seed_squarefree : Squarefree m₀
  r : ℕ
  r_prime : r.Prime
  r_odd : Odd r
  r_fresh : ¬ r ∣ M * A * ℓ
  r_nonresidue : ¬ IsSquare (m₀ : ZMod r)
  seed_unit : m₀.Coprime (M * A * ℓ * r)

namespace ExtendedClass

variable {M m₀ A ℓ : ℕ}

/-- The fresh prime can be chosen larger than the product of the prior moduli. -/
theorem exists_of_seed (hM : 0 < M) (h8 : 8 ∣ M) (hA : 0 < A) (hℓ : ℓ.Prime)
    (hodd : Odd ℓ) (hm : 1 < m₀) (hs : Squarefree m₀) (hc : m₀.Coprime (M * A * ℓ)) :
    Nonempty (ExtendedClass M m₀ A ℓ) := by
  have h2 : 2 ∣ M * A * ℓ :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 8) h8) A) ℓ
  obtain ⟨r, hgt, hr, hrOdd, hmr, hns⟩ :=
    exists_fresh_nonresidue hm (Nat.coprime_two_right.mp (hc.of_dvd_right h2)) hs (M * A * ℓ)
  have hfresh := Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (Nat.mul_pos hM hA) hℓ.pos) hgt
  exact ⟨⟨hM, h8, hA, hℓ, hodd, hm, hs, r, hr, hrOdd, hfresh, hns,
    Nat.coprime_mul_iff_right.mpr ⟨hc, hmr⟩⟩⟩

variable (E : ExtendedClass M m₀ A ℓ)

/-- This product need not be squarefree. -/
def Q : ℕ := M * A * ℓ * E.r

theorem Q_pos : 0 < E.Q :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos E.M_pos E.A_pos) E.ell_prime.pos) E.r_prime.pos

instance : NeZero E.Q := ⟨E.Q_pos.ne'⟩

theorem M_dvd_Q : M ∣ E.Q :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M A) ℓ) E.r

theorem A_dvd_Q : A ∣ E.Q :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left A M) ℓ) E.r

theorem ell_dvd_Q : ℓ ∣ E.Q :=
  dvd_mul_of_dvd_left (dvd_mul_left ℓ (M * A)) E.r

theorem eight_dvd_Q : 8 ∣ E.Q := dvd_trans E.eight E.M_dvd_Q

theorem big : 1 < E.Q :=
  lt_of_lt_of_le (by decide : 1 < 8) (Nat.le_of_dvd E.Q_pos E.eight_dvd_Q)

/-- Reduction at r alone rules out the neutral signature. -/
theorem nontrivial : residueSig E.Q m₀ ≠ 1 := by
  intro he
  have hsq : IsSquare (m₀ : ZMod E.Q) := (residueSig_eq_one_iff E.seed_unit).mp he
  have hd : E.r ∣ E.Q := dvd_mul_left E.r _
  have hr := hsq.map (ZMod.castHom hd (ZMod E.r))
  rw [map_natCast] at hr
  exact E.r_nonresidue hr

/-- The arithmetic part of the prescription is independent of the Galois realization. -/
def allowed (n : ℕ) : Prop := n.Coprime E.Q ∧ residueSig E.Q n = residueSig E.Q m₀

theorem seed_allowed : E.allowed m₀ := ⟨E.seed_unit, rfl⟩

section Galois

variable {G : Type*} [Group G] [TopologicalSpace G]
  (χ : G →* UnitSignatures E.Q) (hopen : ∀ s, IsOpen {g | χ g = s}) (frob : ℕ → G)
  (hgood : ∀ p : ℕ, p.Prime → p.Coprime E.Q → χ (frob p) = residueSig E.Q p)

/-- Use a supplied cyclotomic signature and Frobenius representatives. -/
def prescription : Prescription G (UnitSignatures E.Q) where
  M := E.Q
  big := E.big
  sig := residueSig E.Q
  mod_sig := residueSig_mod E.Q
  sig_one := residueSig_one E.Q
  sig_mul := fun _ _ h => residueSig_mul h
  χ := χ
  self_inv := fun g => residueSig_inv (χ g)
  open_fibres := hopen
  frob := frob
  good := hgood
  s := residueSig E.Q m₀
  nontrivial := E.nontrivial

theorem prescription_allowed (n : ℕ) :
    (E.prescription χ hopen frob hgood).allowed n ↔ E.allowed n := Iff.rfl

theorem prescription_seed_allowed :
    (E.prescription χ hopen frob hgood).allowed m₀ := E.seed_allowed

end Galois

variable {n : ℕ}

theorem coprime_M (hn : E.allowed n) : n.Coprime M := hn.1.of_dvd_right E.M_dvd_Q

theorem coprime_A (hn : E.allowed n) : n.Coprime A := hn.1.of_dvd_right E.A_dvd_Q

theorem coprime_ell (hn : E.allowed n) : n.Coprime ℓ := hn.1.of_dvd_right E.ell_dvd_Q

theorem nonsquare (hn : E.allowed n) : ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  apply E.nontrivial
  rw [← hn.2, residueSig_eq_one_iff hn.1]
  exact ⟨x, Nat.cast_mul x x⟩

theorem gt_one (hn : E.allowed n) : 1 < n := by
  have hns := E.nonsquare hn
  have hz : n ≠ 0 := fun he => hns (he.symm ▸ IsSquare.zero)
  have hu : n ≠ 1 := fun he => hns (he.symm ▸ IsSquare.one)
  exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hz) hu.symm

theorem same_signature (hn : E.allowed n) : residueSig M n = residueSig M m₀ := by
  have : NeZero M := ⟨E.M_pos.ne'⟩
  exact residueSig_of_dvd E.M_dvd_Q hn.1 E.seed_unit hn.2

theorem local_of_allowed (hn : E.allowed n) : localClass M.primeFactors m₀ n := by
  have : NeZero M := ⟨E.M_pos.ne'⟩
  exact residueSig_localClass E.eight (E.coprime_M hn) (E.coprime_M E.seed_allowed)
    (E.same_signature hn)

/-- The discriminants agree up to a unit square even modulo the full M. -/
theorem discriminant_multiplier (hn : E.allowed n) :
    ∃ u : (ZMod M)ˣ, -(A : ZMod M) * n = (-(A : ZMod M) * m₀) * (u : ZMod M) ^ 2 := by
  obtain ⟨u, hu⟩ := (residueSig_eq_iff (E.coprime_M hn) (E.coprime_M E.seed_allowed)).mp
    (E.same_signature hn)
  exact ⟨u, by rw [hu, mul_assoc]⟩

theorem split (hn : E.allowed n)
    (hsplit : localClass M.primeFactors 1 (-(A : ℤ) * m₀)) :
    localClass M.primeFactors 1 (-(A : ℤ) * n) := by
  have h := E.local_of_allowed hn
  refine ⟨(h.1.mul_left _).trans hsplit.1, ?_⟩
  intro p hp hprime
  have : Fact p.Prime := ⟨hprime⟩
  rw [legendreSym.mul, h.2 p hp hprime, ← legendreSym.mul]
  exact hsplit.2 p hp hprime

theorem inert (hn : E.allowed n)
    (hinert : @legendreSym ℓ ⟨E.ell_prime⟩ (-(A : ℤ) * m₀) = -1) :
    @legendreSym ℓ ⟨E.ell_prime⟩ (-(A : ℤ) * n) = -1 := by
  have : Fact ℓ.Prime := ⟨E.ell_prime⟩
  have he := (residueSig_prime (E.coprime_ell hn) (E.coprime_ell E.seed_allowed)).mp
    (residueSig_of_dvd E.ell_dvd_Q hn.1 E.seed_unit hn.2)
  rwa [legendreSym.mul, he, ← legendreSym.mul]

#print axioms residueSig_of_dvd
#print axioms residueSig_localClass
#print axioms exists_of_seed
#print axioms Q_pos
#print axioms M_dvd_Q
#print axioms A_dvd_Q
#print axioms ell_dvd_Q
#print axioms eight_dvd_Q
#print axioms big
#print axioms nontrivial
#print axioms seed_allowed
#print axioms prescription_allowed
#print axioms prescription_seed_allowed
#print axioms coprime_M
#print axioms coprime_A
#print axioms coprime_ell
#print axioms nonsquare
#print axioms gt_one
#print axioms same_signature
#print axioms local_of_allowed
#print axioms discriminant_multiplier
#print axioms split
#print axioms inert

end ExtendedClass
end PrimeTwists
