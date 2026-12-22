import CovolumeSquare
import JacobianNormalized

/-!
# Removing determinant magnitudes over ℤₚ

The Hensel inequality for X²−u at 1 demands one congruence digit at
an odd place and three at 2. The dyadic unit-square index is thus four.
-/
noncomputable section
open Polynomial
open TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Covolume

variable {p : ℕ} [Fact p.Prime]

def depth (p : ℕ) := if p = 2 then 3 else 1
def level (p : ℕ) := if p = 2 then 2 else 1

theorem to_residue_surjective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p) n) := by
  intro x
  exact ⟨x.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩

theorem odd_gt_two (h : p ≠ 2) : 2 < p :=
  lt_of_le_of_ne (Fact.out : p.Prime).two_le h.symm

theorem two_ne_zero_zmod {m : ℕ} (hm : 2 < m) : (2 : ZMod m) ≠ 0 := by
  rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hm

theorem odd_norm_two (h : p ≠ 2) : ‖(2:ℤ_[p])‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  apply le_of_not_gt
  intro hlt
  have hd := (PadicInt.norm_int_lt_one_iff_dvd (p := p) 2).mp (by simpa using hlt)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (odd_gt_two h) (by exact_mod_cast hd)

theorem small_enough (p : ℕ) [Fact p.Prime] : radius p (depth p) < ‖(2:ℤ_[p])‖ ^ 2 := by
  by_cases h : p = 2
  · subst p
    have he : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    norm_num [radius,depth,he]
  · have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simp [depth,h,radius,odd_norm_two h,inv_lt_one_of_one_lt₀ hp]

theorem square_near_one (u : ℤ_[p]ˣ) (h : ‖(u:ℤ_[p])-1‖ < ‖(2:ℤ_[p])‖ ^ 2) :
    u ∈ squares ℤ_[p] := by
  let F : Polynomial ℤ_[p] := X^2 - C (u : ℤ_[p])
  have he : ‖(aeval (1:ℤ_[p])) F‖ < ‖(aeval (1:ℤ_[p])) (derivative F)‖ ^ 2 := by
    simpa [F,derivative_sub,derivative_pow,norm_sub_rev (1:ℤ_[p])] using h
  obtain ⟨x,hx,-⟩ := hensels_lemma he
  have hxx : x^2 = (u:ℤ_[p]) := by simpa [F,sub_eq_zero] using hx
  have hxunit : IsUnit x := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (hxx.symm ▸ u.isUnit)
  refine ⟨hxunit.unit,Units.ext ?_⟩
  rw [powMonoidHom_apply,Units.val_pow_eq_pow_val]
  exact hxx

theorem square_index_padic (p : ℕ) [Fact p.Prime] :
    (squares ℤ_[p]).index = if p = 2 then 4 else 2 := by
  let f := PadicInt.toZModPow (p := p) (depth p)
  have hf := to_residue_surjective p (depth p)
  have hk : (Units.map f.toMonoidHom).ker ≤ squares ℤ_[p] := by
    intro u hu
    have he : f (u:ℤ_[p]) = f 1 := by rw [map_one]; exact congrArg Units.val (show
      Units.map f.toMonoidHom u = 1 from hu)
    have hn := (congruent (depth p) (u:ℤ_[p]) 1).mpr he
    rw [dist_eq_norm,← PadicInt.coe_sub,PadicInt.norm_coe] at hn
    exact square_near_one u (hn.trans_lt (small_enough _))
  have : Fact (1 < p ^ depth p) :=
    ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by unfold depth; split <;> decide)⟩
  rw [squares_index_comap _ (IsLocalRing.surjective_units_map_of_local_ringHom f hf
    (IsLocalHom.of_surjective f hf)) hk]
  by_cases h : p = 2
  · subst p
    exact squares_index_dyadic
  · rw [ite_eq_right h,depth,ite_eq_right h,pow_one,squares_index_finite,
      roots_count (two_ne_zero_zmod (odd_gt_two h))]

end TwoMarked.Covolume
