import CovolumeFourResidues
import CovolumeHensel

/-!
# Counting effective p-adic coordinate blocks

The congruence level k is p at odd places and 4 at the dyadic place.
In both cases reduction modulo k distinguishes the central signs. Thus
the image of the four principal subgroups admits genuine coordinates.
-/
noncomputable section
open Matrix TwoMarked.Orbit TwoMarked.Jacobian.PadicVolume
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable (p : ℕ) [Fact p.Prime]

def red : ℤ_[p] →+* ZMod (p ^ level p) := PadicInt.toZModPow (level p)
def principal : Subgroup (Four ℤ_[p]) := (reduce (red p)).ker
def effectivePrincipal : Subgroup (G ℤ_[p]) := (principal p).map forget
abbrev LocalIndex := G ℤ_[p] ⧸ effectivePrincipal p

theorem level_gt_two : 2 < p ^ level p := by
  by_cases h : p = 2
  · subst p; decide
  · rw [level,ite_eq_right h,pow_one]; exact odd_gt_two h

theorem signs_at_level : principal p ⊓ forget.ker = ⊥ :=
  reduce_ker _ (two_ne_zero_zmod (level_gt_two _))

theorem local_index_raw :
    8 * Nat.card (LocalIndex p) =
      Nat.card SL(2,ZMod (p^level p)) ^ 4 * (if p=2 then 4 else 2)^3 := by
  have : Fact (1 < p ^ level p) := ⟨lt_trans (by decide) (level_gt_two _)⟩
  have h := index_principal (reduce (red p)).ker (signs_at_level p)
  rw [roots_count (by norm_num), reduce_index (red p) (to_residue_surjective p (level p)),
    square_index_padic] at h
  exact h

theorem local_index :
    Nat.card (LocalIndex p) = Nat.card SL(2,ZMod p)^4 * (if p=2 then 2^15 else 1) := by
  have e := local_index_raw p
  by_cases h : p = 2
  · subst p
    rw [show 2 ^ level 2 = 4 by decide,count_mod_four] at e
    rw [sl2_count Nat.prime_two]
    norm_num at e ⊢
    omega
  · rw [level,ite_eq_right h,pow_one,ite_eq_right h] at e
    rw [ite_eq_right h,mul_one]
    omega

noncomputable instance localIndex_fintype : Fintype (LocalIndex p) := by
  have h : Nat.card (LocalIndex p) ≠ 0 := by
    rw [local_index]
    have hc := Nat.card_pos (α := SL(2,ZMod p))
    split <;> positivity
  exact (effectivePrincipal p).fintypeOfIndexNeZero h

theorem local_index_volume :
    (Nat.card (LocalIndex p) : ℝ) * radius p (level p)^12 = groupLocal p := by
  have hp := (Fact.out : p.Prime)
  have he := primeNorm_eq hp Nat.prime_two
  rw [primeNorm] at he
  simp only [Nat.cast_ofNat] at he
  rw [local_index, groupLocal, show (8:ℚ) = 2^3 by norm_num, padic_pow hp, Rat.cast_pow,
    he,radius,_root_.zpow_neg,_root_.zpow_natCast]
  by_cases h : p = 2
  · subst p
    norm_num [level]
    ring
  · simp [level,h,div_eq_mul_inv]
    ring

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.local_index_volume
