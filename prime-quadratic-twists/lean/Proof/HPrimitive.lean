import TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet

/-!
# Primitive congruence classes as bottom rows

Lift a primitive pair of residues to coprime integers and complete
the row to a determinant-one matrix.
-/

namespace PrimeTwists.Hecke
open scoped MatrixGroups

theorem primitive_lift {n : ℕ} (_hn : n ≠ 0) (a b : ℤ) (h : Nat.Coprime (Int.gcd a b) n) :
    ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod n) = a ∧ ((γ 1 1 : ℤ) : ZMod n) = b := by
  obtain ⟨x, hx, hcop⟩ :=
    (TauCeti.EisensteinSeries.nonempty_gammaSet_intCast_iff (N := n) ![a,b]).mpr h
  obtain ⟨γ,ha,hb⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).exists_SL2_row 1
  exact ⟨γ, by rw [ha]; exact congrFun hx 0, by rw [hb]; exact congrFun hx 1⟩

theorem primitive_bezout {n : ℕ} (hn : n ≠ 0) (a b : ℤ) (h : Nat.Coprime (Int.gcd a b) n) :
    ∃ A B c d : ℤ, A ≡ a [ZMOD n] ∧ B ≡ b [ZMOD n] ∧ c * B - d * A = 1 := by
  obtain ⟨γ,ha,hb⟩ := primitive_lift hn a b h
  refine ⟨γ 1 0,γ 1 1,γ 0 0,γ 0 1,(ZMod.intCast_eq_intCast_iff ..).mp ha,
    (ZMod.intCast_eq_intCast_iff ..).mp hb,?_⟩
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  exact hd

#print axioms primitive_lift
#print axioms primitive_bezout
end PrimeTwists.Hecke
