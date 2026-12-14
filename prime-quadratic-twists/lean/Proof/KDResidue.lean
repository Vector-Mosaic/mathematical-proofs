import KDResidueLang
import TauCeti.FieldTheory.Finite.Frobenius

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

namespace PrimeTwists.Descent

/-- Every Galois cocycle in the nonsingular points of a Weierstrass cubic over a finite
field extension is a coboundary. No good reduction hypothesis is needed. -/
theorem residue_h1 {k l : Type*} [Field k] [Finite k] [Field l] [Finite l] [Algebra k l]
    [DecidableEq l] (W : WeierstrassCurve k)
    (c : (l ≃ₐ[k] l) → (W⁄l).toAffine.Point)
    (hc : ∀ σ τ, c (σ * τ) = c σ + Point.map σ.toAlgHom (c τ)) :
    ∃ Q : (W⁄l).toAffine.Point, ∀ σ, c σ = Point.map σ.toAlgHom Q - Q := by
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite l
  let K := AlgebraicClosure l
  let ι := IsScalarTower.toAlgHom k l K
  let g := FiniteField.frobeniusAlgEquivOfAlgebraic k l
  let fr := FiniteField.frobeniusAlgHom k K
  have h0 : c 1 = 0 := by
    have hid (P : (W⁄l).toAffine.Point) : Point.map (1 : l ≃ₐ[k] l).toAlgHom P = P := by
      cases P <;> rfl
    have h := hc 1 1
    rw [one_mul, hid] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hcomm (n : ℕ) : ι.comp (g ^ n).toAlgHom = (fr ^ n).comp ι := by
    ext x
    change ι ((g ^ n) x) = (fr ^ n) (ι x)
    unfold g fr
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
  -- Solve on the generator in the algebraic closure and iterate the cocycle equation.
  obtain ⟨Q, hQ⟩ := residue_lang W (Point.map ι (c g))
  change Point.map fr Q - Q = Point.map ι (c g) at hQ
  have hpow (n : ℕ) : Point.map ι (c (g ^ n)) = Point.map (fr ^ n) Q - Q := by
    induction n with
    | zero =>
      rw [pow_zero, h0, map_zero, pow_zero, eq_comm, sub_eq_zero]
      cases Q <;> rfl
    | succ n ih =>
      have h1 := hcomm 1
      rw [pow_one, pow_one] at h1
      rw [pow_succ', hc, map_add, Point.map_map, h1, ← Point.map_map, ih, map_sub,
        ← hQ, Point.map_map, pow_succ', AlgHom.End_toMul_mul]
      abel
  -- The extension degree kills the generator, so both coordinates already lie in l.
  have hfix : Point.map (fr ^ Module.finrank k l) Q = Q := by
    have h := hpow (Module.finrank k l)
    have hg : g ^ Module.finrank k l = 1 := by
      rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k l]
      exact pow_orderOf_eq_one g
    rw [hg, h0, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hmem : ∃ R : (W⁄l).toAffine.Point, Point.map ι R = Q := by
    rw [Point.exists_map_eq_iff]
    have hx := congrArg Point.xCoord hfix
    have hy := congrArg Point.yCoord hfix
    rw [Point.xCoord_map, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card] at hx
    rw [Point.yCoord_map, TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
      ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card] at hy
    exact ⟨(TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp hx,
      (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp hy⟩
  obtain ⟨R, hR⟩ := hmem
  refine ⟨R, fun σ => ?_⟩
  obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l).surjective σ
  apply Point.map_injective ι
  rw [hpow, map_sub, Point.map_map, hcomm, ← Point.map_map, hR]

#print axioms residue_h1

end PrimeTwists.Descent
