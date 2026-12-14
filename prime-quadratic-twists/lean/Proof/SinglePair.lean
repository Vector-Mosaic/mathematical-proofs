import PairedRanks
import GenusRank

/-!
# Both signed proportions from a single genus sum

The hypothesis states a rank bound on the eigenspace over the imaginary
quadratic field. It does not posit a rank for any prime twist. Both
orders of the factors use the same system of individual class images.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve
open Varying ComplexAdic

variable {B : ShortCurve} {D d : ℤ} {X : Images} {τ : Types}

/-- Algebraic input for this curve. For a nonzero Heegner character
component after tensoring with the rationals, the corresponding
eigenspace has rank at most one. -/
def GenusBound (B : ShortCurve) (X : Images) : Prop :=
  ∀ (D d : ℤ) (S : Sheet B D d), addOrderOf (S.value X) = 0 →
    ∀ (qD : QuadraticAction D) (qd : QuadraticAction d),
      Module.rank ℤ (eigenspace B qD qd) ≤ 1

theorem rank_bound (bound : GenusBound B X) : RankBound B (collection X) := by
  rintro D d h _ ⟨S,R,Z,a,rfl⟩ hy hD hd
  have he : S.value X = (Z.toClass a).point := (S.value_eq R X).trans Z.h
  rw [← he] at hy
  exact rank_pair B hD hd (h.imag.trans (by decide)) Z.qD Z.qd (bound D d S hy Z.qD Z.qd)

theorem class_ranks (hnf : NewformInput embedding)
    (split : FrobeniusAt B X) (inert : ReductionAt B τ X) (bound : GenusBound B X)
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
      AtRank B M d (B.twist d hd).rank ∧ AtRank B M' D (B.twist D hD).rank := by
  let a := artin_at split
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  have he : S.value X = (Z.toClass a).point := (S.value_eq R X).trans Z.h
  rw [he] at hy
  exact at_both hnf (local_reduction (geometry_at inert).lifts) (reversible X)
    (rank_bound bound) S.h hb (Z.toClass a) ⟨S,R,Z,a,rfl⟩ hy hD hd
    hM h8 hN hc hM' h8' hN' hc'

theorem from_one_class (hnf : NewformInput embedding)
    (split : FrobeniusAt B X) (inert : ReductionAt B τ X) (bound : GenusBound B X)
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0) :
    SignedSilverman B := by
  have hM : 0 < 8 * conductor B := Nat.mul_pos (by decide)
    (Nat.pos_of_ne_zero (conductor_ne B))
  have hN := Nat.primeFactors_mono (dvd_mul_left (conductor B) 8) hM.ne'
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast S.h.fixed.ne_zero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast S.h.varying.ne_zero
  obtain ⟨hr,h₁,h₂⟩ := class_ranks hnf split inert bound S hb hy hD hd hM
    (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) S.h) hM (dvd_mul_right _ _) hN
    (pair_avoids (conductor_ne B) (reverse_pair S.h hb))
  exact silverman_of_both hr h₁ h₂

#print axioms rank_bound
#print axioms class_ranks
#print axioms from_one_class
end PrimeTwists.Canonical
