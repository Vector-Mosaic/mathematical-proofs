module

public import PrimeTwists.TransferAt
public import PrimeTwists.GenusUnramified
public import PrimeTwists.GenusNontrivial
public import PrimeTwists.GenusInduction

@[expose] public section

/-!
# Height formula and the arithmetic rank conclusion

The height hypothesis is stated only for class sums in the given
geometric collection. Its character must be unramified, nontrivial
and associated with the indicated factorization of the discriminant.
The two uses of the formula go in opposite directions.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve
open ComplexAdic CategoryTheory GenusInduction

/-- The genus-character case of Gross–Zagier, with the L-function
written as a product of twists. The identity is up to a nonzero
factor, with the normalization absorbed into that factor. -/
def GrossZagier (N : ShortCurve → ℕ) (C : CMCollection) (L : ShortCurve → ℂ → ℂ) : Prop :=
  ∀ (B : ShortCurve) (D d : ℤ) (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0),
    HeegnerPair (N B) D d → ∀ Y : ClassPoint B D d, C B D d Y →
    GenusUnramified Y.qD Y.qd →
    Function.Surjective (Y.qD.χ.comp (Y.qD.mul Y.qd).χ.ker.subtype) →
    Nonempty (Rep.ind (subgroup Y.qD Y.qd).subtype (Rep.of (common Y.qD Y.qd)) ≅
      Rep.of (diagonal Y.qD Y.qd)) →
    Y.height.HeightIdentity (deriv (fun s => L (B.twist D hD) s * L (B.twist d hd) s) 1)

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ} {L : ShortCurve → ℂ → ℂ}
  {C : CMCollection} {E : ShortCurve} {M : ℕ} {a : ℤ}

namespace PairedFamily
variable (P : PairedFamily N w L E M a)

theorem criterion (gz : GrossZagier N C L) {m : ℕ} (hm : (m : ℚ) ≠ 0)
    (h : HeegnerPair (N P.B) P.D (P.d m)) (Y : ClassPoint P.B P.D (P.d m))
    (hY : C P.B P.D (P.d m) Y) :
    addOrderOf Y.point = 0 ↔
      deriv (fun s => L (P.B.twist P.D P.D_ne) s * L (E.twist m hm) s) 1 ≠ 0 := by
  have hram := genus_unramified Y.qD Y.qd h.modD h.modd h.cop
  have hsur := Y.qD.genus_surjective Y.qd (Int.squarefree_natAbs.mpr h.fixed)
    (Int.squarefree_natAbs.mpr h.varying) ((by decide : 1 < 2).trans h.big) h.other
  have hi := gz _ _ _ P.D_ne (P.d_ne hm) h Y hY hram hsur
    ⟨genus_induction _ _ (h.imag.trans (by decide))⟩
  rw [P.twist_eq hm] at hi
  exact Y.criterion hi

include P

theorem prime_analytic (hn : NewformInput embedding) (hc : CMInput N C)
    (gz : GrossZagier N C L) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors a r ∧
      ∃ hr : r.Prime, analyticOrderAt (L (E.primeTwist r hr)) 1 =
        (minimumRank (w (E.primeTwist r hr) : ℤ) : ℕ∞) := by
  obtain ⟨Y,hY⟩ := hc.seed _ _ _ P.seed_pair
  have ht := (P.criterion gz P.m₀_ne P.seed_pair Y hY).mpr P.seed_derivative
  apply (P.prime_points hn hc Y hY ht).mono
  rintro r hr ⟨hM,ha,h,X,hX,ht⟩
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  exact ⟨hM,ha,hr,(P.factor hr' hr.squarefree hM ha).mp
    ((P.criterion gz hr' h X hX).mp ht)⟩

theorem prime_ranks (hn : NewformInput embedding) (hc : CMInput N C)
    (gz : GrossZagier N C L) (gk : LowRank L) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors a r ∧
      ∃ hr : r.Prime, Ranks (E.primeTwist r hr) (minimumRank (w (E.primeTwist r hr) : ℤ)) := by
  apply (P.prime_analytic hn hc gz).mono
  rintro r _ ⟨hM,ha,hr,ho⟩
  exact ⟨hM,ha,hr,gk.ranks _ (P.hL _) _ (minimumRank_le _) ho⟩

end PairedFamily
#print axioms PairedFamily.criterion
#print axioms PairedFamily.prime_analytic
#print axioms PairedFamily.prime_ranks
end PrimeTwists
