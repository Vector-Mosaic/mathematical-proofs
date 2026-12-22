import CovolumeReduce

/-! # Unit square classes over finite residue rings -/
noncomputable section
open Matrix TwoMarked.Orbit
namespace TwoMarked.Covolume

variable {R S : Type} [CommRing R] [CommRing S]

theorem roots_count [NoZeroDivisors R] (h : (2 : R) ≠ 0) :
    Nat.card (Roots R) = 2 := by
  let v : Bool → Rˣ := fun b => if b then 1 else -1
  have hv (b : Bool) : v b ^ 2 = 1 := by cases b <;> simp [v]
  let f : Bool → Roots R := fun b => ⟨v b,hv _⟩
  have hf : Function.Bijective f := by
    constructor
    · have hn : (-1:R) ≠ 1 := fun e => h (by linear_combination -e)
      intro a b h'
      have e : (v a : R) = (v b : R) := congrArg (fun x : Roots R => (x.val : R)) h'
      cases a <;> cases b <;> simp [v,hn,Ne.symm hn] at *
    · rintro ⟨x,hx⟩
      change x^2 = 1 at hx
      have h' : (x:R)^2 = 1 := by rw [← Units.val_pow_eq_pow_val,hx,Units.val_one]
      rcases sq_eq_one_iff.mp h' with e|e
      · exact ⟨true,Subtype.ext (Units.ext e.symm)⟩
      · exact ⟨false,Subtype.ext (Units.ext e.symm)⟩
  rw [← Nat.card_eq_of_bijective _ hf,Nat.card_eq_fintype_card,Fintype.card_bool]

theorem squares_index_finite [Finite R] : (squares R).index = Nat.card (Roots R) := by
  apply Nat.mul_left_cancel (Nat.card_pos (α := squares R))
  rw [Subgroup.card_mul_index,mul_comm]
  exact (Subgroup.card_ker_mul_card_range (powMonoidHom 2 : Rˣ →* Rˣ)).symm

theorem squares_index_dyadic : (squares (ZMod 8)).index = 4 := by
  have h : squares (ZMod 8) = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨u,rfl⟩
    exact (by decide : ∀ x : (ZMod 8)ˣ, x^2 = 1) u
  rw [h,Subgroup.index_bot,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  decide

theorem squares_index_comap (f : Rˣ →* Sˣ) (hf : Function.Surjective f)
    (hk : f.ker ≤ squares R) :
    (squares R).index = (squares S).index := by
  have hm : (squares R).map f = squares S := by
    ext x
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨f u,(map_pow f u 2).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := hf u
      exact ⟨v^2,⟨v,rfl⟩,map_pow f v 2⟩
  rw [← hm, Subgroup.index_map_eq _ hf hk]

end TwoMarked.Covolume
