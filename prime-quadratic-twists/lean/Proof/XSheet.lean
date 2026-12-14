import XBase

/-!
# Choosing the discriminant −39 sheet at level eleven

Write θ for the generator with θ² = θ − 10. Of the conjugate elements
α = θ + 2 and α = 3 − θ, choose one for which π = 3 + 2α vanishes at
the specified place above 103. The cyclic quotient at level eleven
is then chosen so that α acts by −1 on its marking.
-/

noncomputable section
namespace PrimeTwists.Marked11

open Elliptic Elliptic.Specialize Canonical TauCeti
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

variable {B : ShortCurve}

/-- The two genus factors are coprime and their product splits at 11. -/
theorem heegner39 (B : ShortCurve) (hN : conductor B = 11) :
    HeegnerPair (conductor B) (-3) 13 := by
  rw [hN]
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (-3 : ℤ).natAbs.Prime)).squarefree
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (13 : ℤ).natAbs.Prime)).squarefree
  · intro q hq h
    have he := (Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 11)).mp
      (Nat.dvd_of_mem_primeFactors hq)
    subst q
    norm_num

/-- Every ideal above 2 of norm 2 has negative genus sign. -/
theorem genus39 (S : Sheet B (-3) 13) (I : S.F.A) (hi : Ideal.absNorm I.val = 2) :
    S.genus (ClassGroup.mk0 I) = -1 := by
  apply Units.ext
  rw [S.genus_apply _ (by rw [hi]; decide), hi, Nat.cast_ofNat, kroneckerSym_two_right,
    ZMod.χ₈_int_eq_if_mod_eight]
  decide

private def rootSheet (h : HeegnerPair (conductor B) (-3) 13)
    (F : Domain) (hd : NumberField.discr F.K = (-3) * 13) (x : ZMod (conductor B))
    (hx : x^2 - x + F.c = 0) : Sheet B (-3) 13 where
  h := h
  F := F
  disc := hd
  l := levelCRT (conductor_ne B) x
  hl := by
    have he := congrArg (levelCRT (conductor_ne B)) hx
    rw [map_add, map_sub, map_pow, map_intCast, map_zero] at he
    intro i
    exact congrFun he i

private theorem rootSheet_theta (h : HeegnerPair (conductor B) (-3) 13)
    (F : Domain) (hd : NumberField.discr F.K = (-3) * 13) (x : ZMod (conductor B))
    (hx : x^2 - x + F.c = 0) :
    (rootSheet h F hd x hx).quotient F.theta = x := by
  apply (levelCRT (conductor_ne B)).injective
  funext i
  rw [levelCRT_apply]
  exact (rootSheet h F hd x hx).quotient_value i

private theorem theta39 (F : Domain) (hc : F.c = 10) :
    F.theta * F.theta = F.theta - 10 := by
  have h := quadratic_action (F := F) (RingHom.id (𝓞 F.K))
  rw [hc, Int.cast_ofNat] at h
  exact h

private theorem norm39 (F : Domain) (hc : F.c = 10) (x y : ℤ) :
    Algebra.norm ℤ ((x : 𝓞 F.K) + y * F.theta) = x^2 + x*y + 10*y^2 := by
  let z : Orientations.CMOrder F.c := ⟨x,y⟩
  have hz : F.order ((x : 𝓞 F.K) + y * F.theta) = z := by
    rw [map_add, map_mul, map_intCast, map_intCast, Domain.theta, AlgEquiv.apply_symm_apply]
    simpa only [zsmul_eq_mul, mul_one] using z.re_smul_add_im_smul
  rw [← Algebra.norm_eq_of_algEquiv F.order, hz, Algebra.norm_quadraticAlgebra_apply,
    QuadraticAlgebra.norm_def]
  change x*x + 1*x*y - (-F.c)*y*y = _
  rw [hc]
  ring

private theorem alpha_data (F : Domain) (hc : F.c = 10) (α : 𝓞 F.K)
    (ha : α = F.theta + 2 ∨ α = 3 - F.theta) :
    α^2 = 5*α - 16 ∧ (Algebra.norm ℤ α).natAbs = 16 ∧
      Ideal.absNorm (Ideal.span {3 + 2*α}) = 103 := by
  constructor
  · rcases ha with rfl | rfl <;> linear_combination theta39 F hc
  rw [Ideal.absNorm_span_singleton]
  rcases ha with rfl | rfl
  · have hn := norm39 F hc 2 1
    have hp := norm39 F hc 7 2
    norm_num at hn hp
    rw [show 3 + 2*(F.theta + 2) = 7 + 2*F.theta by ring,
      add_comm F.theta 2, hn, hp]
    decide
  · have hn := norm39 F hc 3 (-1)
    have hp := norm39 F hc 9 (-2)
    norm_num at hn hp
    rw [show 3 + 2*(3 - F.theta) = 9 + -(2*F.theta) by ring,
      sub_eq_add_neg, hn, hp]
    decide

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

/-- The choice of place determines which of the two conjugates
vanishes after applying 3 + 2α. Both choices admit the level marking. -/
theorem sheet39 (B : ShortCurve) (hN : conductor B = 11)
    (s : Fibre B 103) :
    ∃ (S : Sheet B (-3) 13) (α : 𝓞 S.F.K),
      (α = S.F.theta + 2 ∨ α = 3 - S.F.theta) ∧ α^2 = 5*α - 16 ∧
      (Algebra.norm ℤ α).natAbs = 16 ∧ S.quotient α = -1 ∧
      residue s S.F (embeddings S.F) (3 + 2*α) = 0 ∧
      Ideal.absNorm (Ideal.span {3 + 2*α}) = 103 := by
  have h := heegner39 B hN
  obtain ⟨F,hd⟩ := pair_field h
  have hc : F.c = 10 := by rw [Domain.c, hd]; decide
  let ρ := residue s F (embeddings F)
  have hprod : (3 + 2*(F.theta + 2)) * (3 + 2*(3 - F.theta)) = 103 := by
    linear_combination -4 * theta39 F hc
  have hz : ρ (3 + 2*(F.theta + 2)) * ρ (3 + 2*(3 - F.theta)) = 0 := by
    rw [← map_mul, hprod, map_ofNat]
    simpa using CharP.cast_eq_zero s.field 103
  obtain ⟨α,x,hax,hr⟩ : ∃ (α : 𝓞 F.K) (x : ZMod (conductor B)),
      ((α = F.theta + 2 ∧ x = -3) ∨ (α = 3 - F.theta ∧ x = 4)) ∧
      ρ (3 + 2*α) = 0 := by
    rcases mul_eq_zero.mp hz with he | he
    · exact ⟨_, -3, Or.inl ⟨rfl, rfl⟩, he⟩
    · exact ⟨_, 4, Or.inr ⟨rfl, rfl⟩, he⟩
  have hx : x^2 - x + F.c = 0 := by
    rw [hc]
    rcases hax with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rw [hN] <;> decide
  let S := rootSheet h F hd x hx
  let q : 𝓞 F.K →ₐ[ℤ] ZMod (conductor B) := S.quotient
  have hθ : q F.theta = x := rootSheet_theta h F hd x hx
  have hq : q α = -1 := by
    rcases hax with ⟨ha,he⟩ | ⟨ha,he⟩
    · rw [ha, map_add, hθ, he, map_ofNat]; ring
    · rw [ha, map_sub, hθ, he, map_ofNat]; ring
  have ha := hax.imp And.left And.left
  obtain ⟨hrel,hn,hπ⟩ := alpha_data F hc α ha
  exact ⟨S, α, ha, hrel, hn, hq, hr, hπ⟩

#print axioms heegner39
#print axioms genus39
#print axioms sheet39

end PrimeTwists.Marked11
