module

public import PrimeTwists.Tate

@[expose] public section

/-!
# Fixed two-power torsion of an involution of determinant minus one

A primitive invariant row for the negative involution evaluates on
fixed vectors in the two-torsion of the scalar ring. This value together
with one unrestricted coordinate determines the vector. The argument
works even when the two integral eigenspaces do not span the Tate module.
-/

namespace PrimeTwists.Descent

open Matrix Kummer
open scoped Classical WeierstrassCurve

private def bit {n : ℕ} (a : ZMod n) : Fin 2 := if a = 0 then 0 else 1

private theorem self_neg_val {n : ℕ} [NeZero n] {a : ZMod n} (ha : -a = a) (hne : a ≠ 0) :
    a.val + a.val = n := by
  have hlt := a.val_lt
  have hpos : a.val ≠ 0 := by
    intro h
    apply hne
    rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]
  have hd : n ∣ a.val + a.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
    simpa only [ha] using neg_add_cancel a
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · rw [Nat.mul_zero] at hk
    omega
  · simpa only [Nat.zero_add, Nat.mul_one] using hk
  · rw [Nat.mul_succ, Nat.mul_succ] at hk
    omega

private theorem bit_inj {n : ℕ} [NeZero n] {a b : ZMod n}
    (ha : -a = a) (hb : -b = b) (h : bit a = bit b) : a = b := by
  by_cases h₁ : a = 0
  · by_cases h₂ : b = 0
    · exact h₁.trans h₂.symm
    · simp [bit, h₁, h₂] at h
  by_cases h₂ : b = 0
  · simp [bit, h₁, h₂] at h
  have h₃ := self_neg_val ha h₁
  have h₄ := self_neg_val hb h₂
  have hv : a.val = b.val := by omega
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hv]

private theorem determined_by_row {R : Type} [CommRing R] (l : Fin 2 → R)
    (i : Fin 2) (hi : l i = 1) {x y : Fin 2 → R}
    (he : l ⬝ᵥ x = l ⬝ᵥ y) (hc : x (1 - i) = y (1 - i)) : x = y := by
  fin_cases i
  · change l 0 = 1 at hi
    change x 1 = y 1 at hc
    simp only [dotProduct, Fin.sum_univ_two, hi, one_mul, hc, add_left_inj] at he
    funext k
    fin_cases k
    · exact he
    · exact hc
  · change l 1 = 1 at hi
    change x 0 = y 0 at hc
    simp only [dotProduct, Fin.sum_univ_two, hi, one_mul, hc, add_right_inj] at he
    funext k
    fin_cases k
    · exact hc
    · exact he

/-- Fixed vectors in a two-dimensional two-adic representation at level j. -/
theorem card_fixed_vectors (C : Mat) (hsq : C * C = 1) (hd : C.det = -1) (j : ℕ) :
    Nat.card {x : V j // redMat j C *ᵥ x = x} ≤ 2 * 2 ^ j := by
  obtain ⟨l, i, hi, hl⟩ := primitiveRow (-C) (by rw [neg_mul_neg, hsq])
    (by rw [det_neg, Fintype.card_fin, hd]; norm_num)
  have hr : red j l ᵥ* (-redMat j C) = red j l := by
    rw [← map_neg, ← red_vecMul, hl]
  have hu : red j l i = 1 := by
    change PadicInt.toZModPow j (l i) = 1
    rw [hi, map_one]
  let A := {x : V j // redMat j C *ᵥ x = x}
  have ht (x : A) : -(red j l ⬝ᵥ x.val) = red j l ⬝ᵥ x.val := by
    have h := congrArg (fun r : V j => r ⬝ᵥ x.val) hr
    change (red j l ᵥ* (-redMat j C)) ⬝ᵥ x.val = red j l ⬝ᵥ x.val at h
    rwa [← dotProduct_mulVec, neg_mulVec, x.property, dotProduct_neg] at h
  let f : A → Fin 2 × ZMod (2 ^ j) := fun x => (bit (red j l ⬝ᵥ x.val), x.val (1 - i))
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨he, hc⟩ := Prod.mk.inj h
    exact Subtype.ext (determined_by_row _ i hu (bit_inj (ht x) (ht y) he) hc)
  simpa only [Nat.card_prod, Nat.card_fin, Nat.card_zmod] using
    Nat.card_le_card_of_injective f inj

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- The bound for any Galois involution reversing the Tate determinant. -/
theorem card_fixed_torsion_of_involution (σ : GQ) (hσ : σ * σ = 1)
    (hd : (Tate.ρ E σ).det = -1) (j : ℕ) :
    Nat.card {X : Tate.Points E // (2 ^ j : ℕ) • X = 0 ∧ Tate.act E σ X = X} ≤
      2 * 2 ^ j := by
  let A := {X : Tate.Points E // (2 ^ j : ℕ) • X = 0 ∧ Tate.act E σ X = X}
  choose v hv using fun X : A => (Tate.tors_kernel E j X.val).mp X.property.1
  have hfix (X : A) : redMat j (Tate.ρ E σ) *ᵥ v X = v X := by
    apply Tate.tors_faithful E j
    rw [← Tate.tors_equivariant, hv, X.property.2]
  let f : A → {x : V j // redMat j (Tate.ρ E σ) *ᵥ x = x} := fun X => ⟨v X, hfix X⟩
  have hinj : Function.Injective f := by
    intro X Y h
    apply Subtype.ext
    rw [← hv X, ← hv Y, show v X = v Y from congrArg Subtype.val h]
  exact (Nat.card_le_card_of_injective f hinj).trans
    (card_fixed_vectors _ (by rw [← map_mul, hσ, map_one]) hd j)

/-- Uniform bound on real points of two-power order in the chosen embedding. -/
theorem card_fixed_torsion (j : ℕ) :
    Nat.card {X : Tate.Points E // (2 ^ j : ℕ) • X = 0 ∧
      Tate.act E (Tate.conjugation Tate.embedding) X = X} ≤ 2 * 2 ^ j :=
  card_fixed_torsion_of_involution E _ (Tate.conjugation_squared Tate.embedding)
    (Tate.determinant E 0 Tate.embedding) j

#print axioms card_fixed_vectors
#print axioms card_fixed_torsion_of_involution
#print axioms card_fixed_torsion

end PrimeTwists.Descent
