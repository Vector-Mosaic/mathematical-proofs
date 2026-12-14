import KDWheelField
import KDWheelAction

/-!
# Numbering the lines of an irreducible quadratic action

For an endomorphism θ satisfying θ² = θ − c with nonsquare discriminant,
a single numbering works for all commuting and conjugating automorphisms.
No generator, basis or scalar extension has to be supplied by the caller.
-/
noncomputable section
namespace PrimeTwists.Descent
open Module Submodule Wheel

variable {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

/-- A commuting automorphism translates the numbering. An automorphism
interchanging θ and 1−θ reflects it. A nonsquare determinant rules out
an even displacement for a translation. -/
theorem exists_wheel (θ : V →ₗ[ZMod q] V) (c : ZMod q) (hd : finrank (ZMod q) V = 2)
    (hn : ¬ IsSquare (1 - 4*c)) (hθ : ∀ v, θ (θ v) = θ v - c • v) :
    ∃ w : ZMod (q+1) ≃ KDLine q V,
      (∀ g : V ≃ₗ[ZMod q] V, (∀ v, g (θ v) = θ (g v)) →
        ∃ d : ZMod (q+1), (∀ i, (w i).val.map g.toLinearMap = (w (i+d)).val) ∧
          (¬ IsSquare (LinearMap.det g.toLinearMap) → ¬ Even d)) ∧
      (∀ g : V ≃ₗ[ZMod q] V, (∀ v, g (θ v) = g v - θ (g v)) →
        ∃ b : ZMod (q+1), ∀ i, (w i).val.map g.toLinearMap = (w (b-i)).val) := by
  let K := Quad c
  let : Field K := (quad_isField hn).toField
  have hK : finrank (ZMod q) K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : Finite K := Finite.of_equiv (ZMod q × ZMod q)
    (QuadraticAlgebra.equivProd (-c) 1).symm
  obtain ⟨I⟩ := nonempty_index (q := q) (K := K) (by
    rw [Nat.card_congr (QuadraticAlgebra.equivProd (-c) 1), Nat.card_prod, Nat.card_zmod])
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hd]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let ρ : K →ₐ[ZMod q] Module.End (ZMod q) V := action θ hθ
  obtain ⟨e,he⟩ := coordinates ρ hK hd v hv
  obtain ⟨w,hw⟩ := I.numbering e
  have unit_of (g : V ≃ₗ[ZMod q] V) : ∃ u : Kˣ, ρ (u : K) v = g v := by
    obtain ⟨x,hx⟩ := e.surjective (g v)
    have hx0 : x ≠ 0 := e.map_ne_zero_iff.mp (hx.symm ▸ g.map_ne_zero_iff.mpr hv)
    exact ⟨Units.mk0 x hx0, (he x).symm.trans hx⟩
  refine ⟨w, ?_, ?_⟩
  · intro g hg
    obtain ⟨u,hu⟩ := unit_of g
    have hgρ : g.toLinearMap = ρ (u : K) := by
      ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [he]
      change g (ρ x v) = ρ (u : K) (ρ x v)
      calc
        _ = ρ x (g v) := action_commuting θ hθ g hg x v
        _ = _ := by
          rw [← hu, ← mul_apply_eq_comp, ← mul_apply_eq_comp (ρ (u : K)),
            ← map_mul, ← map_mul, mul_comm x]
    refine ⟨I.val u, ?_, ?_⟩
    · intro i
      obtain ⟨x,rfl⟩ := I.surj i
      rw [add_comm (I.val x), ← I.mul, hw, hw, Submodule.map_span, Set.image_singleton,
        hgρ, he, he, Units.val_mul, map_mul, mul_apply_eq_comp]
    · rw [hgρ]
      exact mt (I.det_of_even ρ hd u)
  · intro g hg
    obtain ⟨u,hu⟩ := unit_of g
    refine ⟨I.val u, ?_⟩
    intro i
    obtain ⟨x,rfl⟩ := I.surj i
    let y := Units.mk0 (star (x : K)) (star_ne_zero.mpr x.ne_zero)
    have hy : I.val y = -I.val x := I.val_star
      (fun z => ⟨QuadraticAlgebra.norm z, QuadraticAlgebra.algebraMap_norm_eq_mul_star z⟩) x
    have hgx : g (e x) = e ((u*y : Kˣ) : K) := by
      rw [he, he, mul_comm u, Units.val_mul, map_mul, mul_apply_eq_comp, hu]
      exact action_conjugating θ hθ g hg x v
    rw [sub_eq_add_neg, ← hy, ← I.mul, hw, hw, Submodule.map_span, Set.image_singleton, ← hgx]
    rfl

#print axioms exists_wheel
end PrimeTwists.Descent
