import KDInr
import SITBound

/-!
An integral polynomial with leading coefficient q has at most one inertia orbit
of nonintegral roots, provided its coefficients are inertia invariant. The local
valuation input is isolated in the bound on a single inertia invariant product.
-/

namespace PrimeTwists.ShaProof

open Descent Polynomial
open scoped Classical

variable {q : ℕ} [Fact q.Prime]
local notation "v" => TateReduction.valuation q

theorem inr_one (q : ℕ) [Fact q.Prime] : Inr q 1 := by
  intro x _
  simp

theorem inr_mul {g h : GQ} (hg : Inr q g) (hh : Inr q h) : Inr q (g*h) := by
  intro x hx
  have hx' : v (h x) ≤ 1 := by simpa using (v).map_add_le (hh x hx).le hx
  rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (g (h x)) (h x) x]
  exact (v).map_add_lt (hg _ hx') (hh _ hx)

theorem inr_nonintegral {g : GQ} (hg : Inr q g) {x : Tate.K} (hx : 1 < v x) :
    1 < v (g x) := by
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hg0 : 0 < v (g x) := (v).pos_iff.mpr ((_root_.map_ne_zero g).mpr ((v).pos_iff.mp hx0))
  have hi : v x⁻¹ < 1 := by rw [map_inv₀, inv_lt_one₀ hx0]; exact hx
  have hg' : v (g x⁻¹) < 1 := by simpa using (v).map_add_lt (hg _ hi.le) hi
  rwa [map_inv₀, map_inv₀, inv_lt_one₀ hg0] at hg'

theorem inr_roots_transitive
    (hloss : ∀ a : Tate.K, (∀ g : GQ, Inr q g → g a = a) → 1 < v a → 1 ≤ v (q*a : Tate.K))
    (P : Tate.K[X]) (hi : ∀ n, v (P.coeff n) ≤ 1) (hl : P.leadingCoeff = q)
    (hP : ∀ g : GQ, Inr q g → P.map g.toRingHom = P)
    {x y : Tate.K} (hx : P.IsRoot x) (hy : P.IsRoot y) (hxv : 1 < v x) (hyv : 1 < v y) :
    ∃ g : GQ, Inr q g ∧ g x = y := by
  have hne : P ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hl
    exact (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) hl.symm
  let O : Set Tate.K := {z | ∃ g : GQ, Inr q g ∧ g x = z}
  have hroot (z : Tate.K) (hz : z ∈ O) : P.IsRoot z := by
    obtain ⟨g, hg, rfl⟩ := hz
    change P.eval (g.toRingHom x) = 0
    rw [← hP g hg, eval_map_apply, hx, map_zero]
  have hf : O.Finite := (finite_setOfPred_isRoot hne).subset hroot
  let S := hf.toFinset
  have hS (z : Tate.K) : z ∈ S ↔ z ∈ O := hf.mem_toFinset
  have hxS := (hS x).mpr ⟨1, inr_one q, rfl⟩
  have hv (z : Tate.K) (hz : z ∈ S) : 1 < v z := by
    obtain ⟨g, hg, rfl⟩ := (hS z).mp hz
    exact inr_nonintegral hg hxv
  have hfixed (g : GQ) (hg : Inr q g) : g (∏ a ∈ S, a) = ∏ a ∈ S, a := by
    have he : S.image g = S := by
      apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective S g.injective).ge
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨h, hh, rfl⟩ := (hS a).mp ha
      exact (hS _).mpr ⟨g*h, inr_mul hg hh, rfl⟩
    rw [map_prod, ← Finset.prod_image (f := fun a => a) g.injective.injOn, he]
  have hgt : 1 < v (∏ a ∈ S, a) := by
    rw [map_prod]
    simpa only [Finset.prod_const_one] using
      (Finset.prod_lt_prod₀ (s := S) (f := fun _ => 1) (g := fun a => v a)
        (fun _ _ => zero_lt_one) (fun a ha => (hv a ha).le) ⟨x,hxS,hxv⟩)
  have hb := hloss _ hfixed hgt
  apply (hS y).mp
  by_contra hny
  have hu := leading_mul_prod_roots_le v P hi (insert y S)
    (fun z hz => (Finset.mem_insert.mp hz).elim (fun he => he.symm ▸ hy)
      (fun hz => hroot z ((hS _).mp hz)))
    (fun z hz => (Finset.mem_insert.mp hz).elim (fun he => he.symm ▸ hyv) (hv z))
  rw [hl, Finset.prod_insert hny, mul_comm y, ← mul_assoc, map_mul] at hu
  exact (one_lt_mul_of_le_of_lt hb hyv).not_ge hu

end PrimeTwists.ShaProof
