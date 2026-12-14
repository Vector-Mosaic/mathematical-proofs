module

public import PrimeTwists.Class
public import PrimeTwists.PrescriptionCRT
public import PrimeTwists.LocalSquare

@[expose] public section

/-!
# The exact signature of a family of local square classes

The factor 8 records the dyadic unit, and each odd prime occurs once.
This modulus divides every admissible shift, including shifts divisible
by additional primes. The excluded square 1 rules out the trivial signature.
-/

namespace PrimeTwists

private theorem primes_prod_dvd (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (M : ℕ)
    (hd : ∀ p ∈ T, p ∣ M) : (∏ p ∈ T, p) ∣ M := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hn ih =>
    rw [Finset.prod_insert hn]
    have hT (q : ℕ) (hq : q ∈ T) := hp q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ T, q) := by
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      exact (Nat.coprime_primes (hp p (Finset.mem_insert_self _ _)) (hT q hq)).mpr
        (fun he => hn (he ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self _ _))
      (ih hT fun q hq => hd q (Finset.mem_insert_of_mem hq))

/-- Realize the prescribed local unit square classes by one nontrivial
cyclotomic signature, with exactly the original prime support. -/
theorem exact_signature (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (v : Seed.PadicUnits S hS)
    (hsq : ∀ n : ℕ, Seed.AtUnits S hS v n → ¬ IsSquare n)
    (M : ℕ) (h8 : 8 ∣ M) (hM : ∀ p ∈ S, p ∣ M) :
    ∃ (m : ℕ) (D : Prescription GQ (UnitSignatures m)), D.frob = frob ∧ D.M = m ∧
      m ∣ M ∧ m.primeFactors = S ∧ (∀ n, D.allowed n ↔ Seed.AtUnits S hS v n) := by
  let T := S.erase 2
  let m := 8 * ∏ p ∈ T, p
  have hp (p : ℕ) (h : p ∈ T) := hS p (Finset.mem_of_mem_erase h)
  have ho (p : ℕ) (h : p ∈ T) : p ≠ 2 := (Finset.mem_erase.mp h).1
  have he : 4 * ∏ p ∈ S, p = m := by
    rw [← Finset.mul_prod_erase S (fun p => p) h2, ← mul_assoc]
    rfl
  have hm : m ≠ 0 ∧ 8 ∣ m ∧ m.primeFactors = S := by
    rw [← he]
    exact Seed.exact_modulus S h2 hS
  obtain ⟨hne, h8m, hsupp⟩ := hm
  let : NeZero m := ⟨hne⟩
  have hdiv : m ∣ M := by
    have hc : Nat.Coprime 8 (∏ p ∈ T, p) := by
      exact Nat.coprime_prod_right_iff.mpr fun p h =>
        ((Nat.coprime_primes Nat.prime_two (hp p h)).mpr (ho p h).symm).pow_left 3
    exact hc.mul_dvd_of_dvd_of_dvd h8 (primes_prod_dvd T hp M fun p h =>
      hM p (Finset.mem_of_mem_erase h))
  obtain ⟨u, hu, hv⟩ := Seed.exists_padic_representatives S h2 hS v
  obtain ⟨_, a, _, _, _, _, ha⟩ := Seed.combined_class S h2 hS u hu
  have cop {n : ℕ} (h : Seed.Prescribed S u n) : n.Coprime m := by
    have havoid : Seed.Avoids m.primeFactors n := hsupp.symm ▸ h.avoids hu
    simpa only [Int.natAbs_natCast] using havoid.coprime hne
  have iff_sig (n : ℕ) :
      n.Coprime m ∧ residueSig m n = residueSig m a ↔ Seed.AtUnits S hS v n := by
    rw [← hv n]
    constructor
    · rintro ⟨hn, heq⟩
      apply (ha.iff_localClass n).mpr
      rw [← hsupp]
      exact residueSig_localClass h8m hn (cop ha) heq
    · intro hn
      have hl := (ha.iff_localClass n).mp hn
      refine ⟨cop hn, (residueSig_eq_iff_tests T hp ho (cop hn) (cop ha)).mpr ?_⟩
      exact ⟨Int.natCast_modEq_iff.mp hl.1,
        fun p h => hl.2 p (Finset.mem_of_mem_erase h) (hp p h)⟩
  have hnt : residueSig m a ≠ 1 := by
    intro h
    exact hsq 1 ((iff_sig 1).mp ⟨Nat.coprime_one_left _, (residueSig_one m).trans h.symm⟩)
      ⟨1, by simp⟩
  have hpos := Nat.pos_of_ne_zero hne
  obtain ⟨χ, hopen, hgood⟩ := cyclotomic_signature m hpos
  let D : Prescription GQ (UnitSignatures m) :=
    { M := m
      big := lt_of_lt_of_le (by decide : 1 < 8) (Nat.le_of_dvd hpos h8m)
      sig := residueSig m
      mod_sig := residueSig_mod m
      sig_one := residueSig_one m
      sig_mul := fun _ _ h => residueSig_mul h
      χ := χ
      self_inv := fun g => residueSig_inv (χ g)
      open_fibres := hopen
      frob := frob
      good := hgood
      s := residueSig m a
      nontrivial := hnt }
  exact ⟨m, D, rfl, rfl, hdiv, hsupp, iff_sig⟩

#print axioms exact_signature

end PrimeTwists
