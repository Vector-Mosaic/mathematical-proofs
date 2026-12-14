module

public import PrimeTwists.GenusCharacter
public import PrimeTwists.Seed
public import TauCeti.Data.Int.Sign

@[expose] public section

/-!
# The primitive odd-discriminant character and the twist sign

Each prime dividing the squarefree modulus is necessary in the conductor.
A nonresidue at that prime and the residue one at all the others give
an explicit obstruction to lowering the modulus. At two the Kronecker
factor must be separated from the Jacobi symbol used in the seed argument.
-/

namespace PrimeTwists
open TauCeti

variable {d : ℤ} {n : ℕ}

/-- A local nonresidue can be detected without changing any other prime
component of the Jacobi symbol. -/
private theorem jacobi_witness {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hk : k ≠ 0) (hc : p.Coprime k) :
    ∃ a : ℤ, a ≡ 1 [ZMOD k] ∧ jacobiSym a (p * k) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  let e := ZMod.chineseRemainder hc
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e.symm (u, 1))
  have h := congrArg e ha
  rw [map_intCast, e.apply_symm_apply] at h
  have hap : (a : ZMod p) = u := congrArg Prod.fst h
  have hak : (a : ZMod k) = 1 := congrArg Prod.snd h
  rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff] at hak
  have hp' : legendreSym p a = -1 := by rw [legendreSym, hap]; exact hu
  refine ⟨a, hak, ?_⟩
  rw [jacobiSym.mul_right' _ hp.ne_zero hk, ← jacobiSym.legendreSym.to_jacobiSym, hp',
    jacobiSym.mod_left' hak.eq, jacobiSym.one_left, mul_one]

/-- The Kronecker character of an odd squarefree discriminant has
conductor exactly its absolute value. This includes the modulus one. -/
theorem genusChar_isPrimitive (hD : d ≡ 1 [ZMOD 4]) (hs : Squarefree d.natAbs) :
    (genusChar hD).IsPrimitive := by
  have : NeZero d.natAbs := ⟨hs.ne_zero⟩
  have hodd : Odd d.natAbs := by
    have h4 : d % 4 = 1 := hD.eq.trans (by norm_num)
    exact Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
  let χ := genusChar hD
  refine Nat.dvd_antisymm χ.conductor_dvd_level ?_
  suffices h : d.natAbs.primeFactors ⊆ χ.conductor.primeFactors by
    simpa only [Nat.prod_primeFactors_of_squarefree hs] using
      (Nat.prod_primeFactors_dvd_iff χ.conductor_ne_zero).mpr h
  intro p hpd
  obtain ⟨hp, hpD, _⟩ := Nat.mem_primeFactors.mp hpd
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, χ.conductor_ne_zero⟩
  by_contra hmiss
  have ho := hodd.ne_two_of_dvd_nat hpD
  obtain ⟨k, hk⟩ := hpD
  have hk0 : k ≠ 0 := right_ne_zero_of_mul (hk ▸ hs.ne_zero)
  have hcop : p.Coprime k := Nat.coprime_of_squarefree_mul (hk ▸ hs)
  have hc : χ.conductor ∣ k :=
    (hp.coprime_iff_not_dvd.mpr hmiss).symm.dvd_of_dvd_mul_left
      (χ.conductor_dvd_level.trans (dvd_of_eq hk))
  obtain ⟨a, ha, hval⟩ := jacobi_witness hp ho hk0 hcop
  rw [← hk] at hval
  have hca : IsCoprime a (d.natAbs : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hbad
    exact (by decide : (-1 : ℤ) ≠ 0) (hval.symm.trans
      (jacobiSym.eq_zero_iff.mpr ⟨hs.ne_zero, hbad⟩))
  have ha' : (a : ZMod χ.conductor) = 1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff]
    exact ha.of_dvd (Int.natCast_dvd_natCast.mpr hc)
  have hχ := χ.primitiveCharacter_apply_of_isCoprime hca
  rw [ha', map_one] at hχ
  change (1 : ℂ) = genusChar hD a at hχ
  rw [genusChar_apply, kroneckerSym_eq_jacobiSym_natAbs hD, hval] at hχ
  norm_num at hχ

theorem genusChar_neg_natCast (hD : d ≡ 1 [ZMOD 4]) (n : ℕ) :
    genusChar hD (-(n : ZMod d.natAbs)) = (kroneckerSym d (-(n : ℤ)) : ℂ) := by
  simpa only [Int.cast_neg, Int.cast_natCast] using genusChar_apply hD (-(n : ℤ))

theorem genusChar_twist_data (hs : Squarefree d) (hD : d ≡ 1 [ZMOD 4])
    (hc : d.gcd n = 1) :
    (genusChar hD).IsPrimitive ∧ (genusChar hD).IsQuadratic ∧ n.Coprime d.natAbs ∧
      genusChar hD (-(n : ZMod d.natAbs)) = (kroneckerSym d (-(n : ℤ)) : ℂ) :=
  ⟨genusChar_isPrimitive hD (Int.squarefree_natAbs.mpr hs), genusChar_isQuadratic hD,
    Nat.Coprime.symm hc, genusChar_neg_natCast hD n⟩

/-- The Fricke eigenvalue after twisting is the negative of an integer unit.
The integer equality is the form needed by the root-number calculation. -/
theorem genusChar_twist_sign (w : ℤˣ) (hs : Squarefree d) (hD : d ≡ 1 [ZMOD 4])
    (hc : d.gcd n = 1) :
    ∃ s : ℤˣ, (s : ℤ) = (w : ℤ) * kroneckerSym d (-(n : ℤ)) ∧
      (-((w : ℤ) : ℂ)) * genusChar hD (-(n : ZMod d.natAbs)) = -((s : ℤ) : ℂ) := by
  obtain ⟨_, _, _, hval⟩ := genusChar_twist_data hs hD hc
  have hne : kroneckerSym d (-(n : ℤ)) ≠ 0 := by
    rw [Ne, kroneckerSym_eq_zero_iff, not_ne_iff]
    simpa using hc
  rw [hval]
  rcases (kroneckerSym_trichotomy d (-(n : ℤ))).resolve_left hne with h | h
  · exact ⟨w, by simp [h], by simp [h]⟩
  · exact ⟨-w, by simp [h], by simp [h]⟩

namespace Seed

private theorem odd_jacobi_part (hD : d ≡ 1 [ZMOD 4]) (hn : n ≠ 0) :
    jacobiSym d (n / 2 ^ n.factorization 2) = jacobiSym d n := by
  have h2 : d ≡ 1 [ZMOD (2 : ℕ)] := hD.of_dvd (by decide)
  have hj : jacobiSym d 2 = 1 :=
    (jacobiSym.mod_left' h2.eq).trans (jacobiSym.one_left 2)
  have h := jacobiSym.mul_right' d (pow_ne_zero (n.factorization 2) two_ne_zero)
    (Nat.ordCompl_pos 2 hn).ne'
  rw [Nat.ordProj_mul_ordCompl_eq_self, jacobiSym.pow_right, hj, one_pow, one_mul] at h
  exact h.symm

theorem dyadic_eq (hD : d ≡ 1 [ZMOD 4]) : ZMod.χ₈ d = dyadic d := by
  have h4 : d % 4 = 1 := hD.eq.trans (by norm_num)
  rw [ZMod.χ₈_int_eq_if_mod_eight, dyadic, ite_eq_right (by omega : d % 2 ≠ 0)]
  have h8 : d % 8 = 1 ∨ d % 8 = 7 ↔ d ≡ 1 [ZMOD 8] := by
    unfold Int.ModEq
    omega
  simp only [h8]

/-- The ordinary Kronecker factor includes the real sign and precisely
the power of the dyadic character omitted by the Jacobi symbol. -/
theorem kronecker_neg_natCast (hD : d ≡ 1 [ZMOD 4]) (hn : n ≠ 0) :
    kroneckerSym d (-(n : ℤ)) = d.sign * dyadic d ^ n.factorization 2 * jacobiSym d n := by
  have hneg : -(n : ℤ) < 0 := by omega
  have hd : d ≠ 0 := by rintro rfl; revert hD; decide
  rw [kroneckerSym_of_ne_zero d hneg.ne, Int.natAbs_neg, Int.natAbs_natCast, dyadic_eq hD,
    odd_jacobi_part hD hn]
  simp only [and_iff_left hneg, Int.ite_lt_zero_eq_sign hd]

/-- Convert the coprime root-number formula for primitive quadratic twists
to the signed square-class formula used in the seed construction. -/
theorem OddRootTwistRule.of_kronecker {E : ShortCurve} {w : ShortCurve → ℤˣ} (hn : n ≠ 0)
    (rule : ∀ (d : ℤ) (hd : (d : ℚ) ≠ 0), Squarefree d → d ≡ 1 [ZMOD 4] → d.gcd n = 1 →
      (w (E.twist d hd) : ℤ) = (w E : ℤ) * kroneckerSym d (-(n : ℤ))) :
    OddRootTwistRule E n w := by
  intro d hd hsq hD hc
  rw [rule d hd hsq hD hc, kronecker_neg_natCast hD hn, ← mul_assoc, ← mul_assoc]

end Seed

#print axioms Seed.dyadic_eq
#print axioms Seed.kronecker_neg_natCast
#print axioms Seed.OddRootTwistRule.of_kronecker
#print axioms genusChar_isPrimitive
#print axioms genusChar_neg_natCast
#print axioms genusChar_twist_data
#print axioms genusChar_twist_sign

end PrimeTwists
