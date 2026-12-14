import TwoProof
import KDSeed

/-!
# Exact rank on the prime class at five modulo eight

The projection detects the genus sum and the elementary argument for
the complementary twist fixes the order of the two ranks.
-/
noncomputable section
namespace PrimeTwists.Congruent
open Canonical Varying ComplexAdic Elliptic.Specialize
open scoped Classical WeierstrassCurve

theorem sheet_infinite (S : Sheet E (-3) 5) :
    addOrderOf (S.value parametrization.system) = 0 := by
  by_contra h
  have hi := seed_projection S
  have ha : addOrderOf (S.value parametrization.system) • S.project parametrization.system = 0 := by
    rw [Sheet.project, nsmul_sub, addOrderOf_nsmul_eq_zero, smul_comm, ← map_nsmul,
      addOrderOf_nsmul_eq_zero, map_zero, zsmul_zero, sub_zero]
  have hb := addOrderOf_dvd_of_nsmul_eq_zero ha
  rw [hi, zero_dvd_iff] at hb
  exact h hb

theorem rank_one_five (hnf : NewformInput embedding) :
    ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      (E.primeTwist p hp).rank = 1 ∧ (E.negPrimeTwist p hp).rank = 1 := by
  obtain ⟨S⟩ := exists_sheet initial
  have hn : (conductor E).primeFactors ⊆ Nat.primeFactors 8 := by rw [conductor_eq]; decide +kernel
  have h := parametrization.specialize
  have bound : GenusBound E parametrization.system := Descent.genus_bound parametrization
    (fun _ _ _ _ => by rw [parametrization.system_eq])
  obtain ⟨he,h₁,-⟩ := class_ranks hnf h.cm.split h.cm.reduction bound S (by decide)
    (sheet_infinite S) (by norm_num) (by norm_num)
    (by decide) (by decide) hn (by decide) (by decide) (by decide) hn (by decide)
  have hc : (E.twist ((-3 : ℤ) : ℚ) (by norm_num)).rank = 0 := by
    simpa [ShortCurve.negPrimeTwist] using neg_rank_zero_three (by decide : Nat.Prime 3) rfl
  rw [hc, zero_add] at he
  rw [he] at h₁
  apply h₁.mono
  rintro p hp ⟨_,hl,hp',hr⟩
  have h8 : p % 8 = 5 := by
    have h8 := hl.1.eq
    omega
  refine ⟨h8,hp,by simpa using hr,?_⟩
  rw [twist_sign]
  simpa using hr

#print axioms rank_one_five
end PrimeTwists.Congruent
