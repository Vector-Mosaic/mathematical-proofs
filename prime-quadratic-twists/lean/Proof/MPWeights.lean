import MPClasses

/-! The number of unit square roots modulo a modulus as a quadratic character sum. -/

noncomputable section

namespace PrimeTwists.Moment

open scoped Classical

variable {M d r : ℕ} [NeZero M]

/-- The weight counts square roots among units. It is zero on nonunits. -/
def weight (M : ℕ) [NeZero M] (d : ℕ) : ℂ :=
  ∑ a : (ZMod M)ˣ, if (a : ZMod M)^2 = (d : ZMod M) then (1:ℂ) else 0

theorem weight_mul_sq (d : ℕ) (hr : r.Coprime M) : weight M (d*r^2) = weight M d := by
  symm
  let u := ((ZMod.isUnit_iff_coprime r M).mpr hr).unit
  apply Fintype.sum_equiv (Equiv.mulRight u)
  intro a
  change (if (a : ZMod M)^2 = (d : ZMod M) then (1:ℂ) else 0) =
    (if (((a * u : (ZMod M)ˣ) : ZMod M)^2) = ((d*r^2 : ℕ) : ZMod M) then (1:ℂ) else 0)
  rw [Units.val_mul, mul_pow, Nat.cast_mul, Nat.cast_pow]
  exact (if_congr ⟨(u.isUnit.pow 2).mul_right_cancel, fun h => congrArg (· * (u:ZMod M)^2) h⟩
    rfl rfl).symm

theorem weight_eq_zero (hd : ¬ d.Coprime M) : weight M d = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [ite_eq_right]
  intro he
  apply hd
  rw [← ZMod.isUnit_iff_coprime, ← he]
  exact a.isUnit.pow 2

theorem weight_coprime (hd : weight M d ≠ 0) : d.Coprime M :=
  of_not_not (mt weight_eq_zero hd)

theorem weight_localClass (h8 : 8 ∣ M) (hd : weight M d ≠ 0) :
    localClass M.primeFactors 1 d := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have he : (a : ZMod M)^2 = (d : ZMod M) := by
    by_contra hn
    exact ha (ite_eq_right hn)
  have hu : (a:ZMod M).val.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact a.isUnit
  have hs : d ≡ 1 * (a:ZMod M).val ^ 2 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, one_mul, Nat.cast_pow, ZMod.natCast_zmod_val, he]
  have hc := weight_coprime hd
  have hsig := (residueSig_eq_iff_nat hc (Nat.coprime_one_left M)).mpr ⟨_,hu,hs⟩
  simpa only [Nat.cast_one] using residueSig_localClass h8 hc (Nat.coprime_one_left M) hsig

private theorem character_sum_units (χ : DirichletCharacter ℂ M) :
    (∑ a : (ZMod M)ˣ, χ a) = if χ = 1 then (M.totient : ℂ) else 0 := by
  split
  · next he =>
      simp [he, MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  · next hn =>
      by_contra hs
      apply hn
      apply MulChar.ext
      intro u
      rw [MulChar.one_apply_coe]
      apply mul_right_cancel₀ hs
      rw [one_mul, Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun a => (map_mul χ _ _).symm

/-- Averaging over all square roots cancels exactly the characters whose square is nontrivial. -/
theorem weight_eq_sum (d : ℕ) :
    weight M d = ∑ ψ : DirichletCharacter ℂ M,
      (if ψ^2 = 1 then (1:ℂ) else 0) * ψ d := by
  have ht : (M.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  calc
    weight M d = ∑ a : (ZMod M)ˣ, (∑ ψ : DirichletCharacter ℂ M,
        (ψ^2) a * ψ d) / M.totient := by
      apply Fintype.sum_equiv (Equiv.inv _)
      intro a
      have he : ((↑(a⁻¹) : ZMod M)^2 * d = 1) ↔ ((a:ZMod M)^2 = d) := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul_eq_iff_eq_mul,
          mul_one, Units.val_pow_eq_pow_val, eq_comm]
      simp_rw [Equiv.inv_apply, MulChar.pow_apply' _ two_ne_zero, ← map_pow, ← map_mul]
      rw [DirichletCharacter.sum_characters_eq, if_congr he rfl rfl]
      split
      · exact (div_self ht).symm
      · rw [zero_div]
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [← Finset.sum_mul, character_sum_units]
      split
      · rw [one_mul, mul_comm, mul_div_cancel_right₀ _ ht]
      · rw [zero_mul, zero_div]

end PrimeTwists.Moment
