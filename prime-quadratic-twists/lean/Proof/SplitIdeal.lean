import ClassCharacter

/-!
# Choosing the other prime over a split rational prime

The splitting character gives two distinct primes of norm p in the full
ring of integers. At most one can lie in the kernel of the specified map,
since each is maximal and the kernel is proper.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti TauCeti.Multiquadratic
open scoped NumberField nonZeroDivisors

theorem split_ideal {F : Domain} {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp : 3 < p) (hs : kroneckerSym (NumberField.discr F.K) p = 1)
    (ρ : 𝓞 F.K →+* k) :
    ∃ P : F.A, Ideal.absNorm P.val = p ∧ ∃ z ∈ P.val, ρ z ≠ 0 := by
  have hsplit : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F.K)).ncard = 2 := by
    apply (fundamentalDiscriminantChar_discr_eq_one_iff F.dim p).mp
    simpa only [Int.cast_natCast] using
      (fundamentalDiscriminantChar_intCast (isFundamentalDiscr_discr F.dim) (p : ℤ)).trans hs
  by_contra h
  have eq_ker (P : Ideal (𝓞 F.K)) (hP : P ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
      (𝓞 F.K)) : P = RingHom.ker ρ := by
    have hn := @Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank F.K _ _ p P hP.1 hP.2
      (hsplit.trans F.dim.symm)
    have hpos : 0 < Ideal.absNorm P := by omega
    have hm := hP.1.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp hpos.ne')
    apply hm.eq_of_le (RingHom.ker_ne_top ρ)
    intro z hz
    rw [RingHom.mem_ker]
    by_contra hne
    exact h ⟨⟨P, Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp hpos⟩, hn, z, hz, hne⟩
  obtain ⟨P, Q, hne, he⟩ := Set.ncard_eq_two.mp hsplit
  apply hne
  exact (eq_ker P (by rw [he]; simp)).trans (eq_ker Q (by rw [he]; simp)).symm

#print axioms split_ideal
end PrimeTwists.Elliptic
