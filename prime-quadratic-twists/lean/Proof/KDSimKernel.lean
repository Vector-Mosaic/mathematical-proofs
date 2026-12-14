import PrimeTwists.Division

/-!
# Simultaneous Kummer translations

On the kernel of the linear action, the translation made by the square
of cσ is the projection (1+c)z(σ). A primitive invariant row detects
a translation of bounded index. Two actions with the same linear kernel
over a quadratic field can be treated together by taking one of two
witnesses or their product.
-/

noncomputable section

namespace PrimeTwists.Descent.Sim
open Kummer Matrix

/-- Loss of at most the two-part of 4B in the order of the translation. -/
def Large (j B : ℕ) (v : V j) : Prop := 2 ^ j ∣ 4 * B * addOrderOf v

private theorem order_comparable {j : ℕ} (x y : V j) :
    addOrderOf x ∣ addOrderOf y ∨ addOrderOf y ∣ addOrderOf x := by
  have hd (v : V j) : addOrderOf v ∣ 2 ^ j :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZModModule.char_nsmul_eq_zero _ v)
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hd x)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hd y)
  rw [ha, hb]
  exact (le_total a b).imp (pow_dvd_pow 2) (pow_dvd_pow 2)

/-- A smaller-order term cannot cancel a large term on a two-group. -/
private theorem large_add {j B : ℕ} {x y : V j} (hx : Large j B x) (hy : ¬Large j B y) :
    Large j B (x + y) := by
  have h₀ (m : ℕ) (ha : addOrderOf (x + y) ∣ m) (hb : addOrderOf y ∣ m) :
      2 ^ j ∣ 4 * B * m := by
    have hz : m • x = 0 := by
      have hs := addOrderOf_dvd_iff_nsmul_eq_zero.mp ha
      rw [smul_add, addOrderOf_dvd_iff_nsmul_eq_zero.mp hb, add_zero] at hs
      exact hs
    exact dvd_trans hx (mul_dvd_mul_left _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz))
  rcases order_comparable (x + y) y with h | h
  · exact (hy (h₀ _ h (dvd_refl _))).elim
  · exact h₀ _ (dvd_refl _) h

variable {G : Type*} [Group G] (A : Action G) {c : G} (hc : c * c = 1)

/-- The translation vector after squaring an element in the coset of c. -/
def delta (c : G) (j : ℕ) (σ : G) : V j :=
  A.trans j ((c * σ) * (c * σ))

include hc

private theorem delta_eq {j : ℕ} {σ : G} (hσ : A.linear j σ = 1) :
    delta A c j σ = A.linear j c *ᵥ A.trans j σ + A.trans j σ := by
  have h := A.trans_mul j c c
  rw [hc, A.trans_one] at h
  rw [delta, A.trans_mul, map_mul, hσ, mul_one, A.trans_mul, mulVec_add,
    mulVec_mulVec, ← map_mul, hc, map_one, one_mulVec]
  rw [← add_zero (A.linear j c *ᵥ A.trans j σ + A.trans j σ), h]
  abel

private theorem delta_mul {j : ℕ} {σ τ : G} (hσ : A.linear j σ = 1)
    (hτ : A.linear j τ = 1) :
    delta A c j (σ * τ) = delta A c j σ + delta A c j τ := by
  rw [delta_eq A hc (by rw [map_mul, hσ, hτ, one_mul] : A.linear j (σ * τ) = 1),
    delta_eq A hc hσ, delta_eq A hc hτ, A.trans_mul, hσ, one_mulVec, mulVec_add]
  abel

/-- One factor of two kills the quadratic character and the other arises
from applying an invariant row to 1+c. -/
private theorem large_single (χ : G →* ℤˣ) (hd : (A.ρ c).det = -1)
    {j B : ℕ} (hb : (A.translations j).index ∣ B) :
    ∃ σ, χ σ = 1 ∧ A.linear j σ = 1 ∧ Large j B (delta A c j σ) := by
  obtain ⟨l,i,hi,hl⟩ := primitiveRow (A.ρ c) (by rw [← map_mul, hc, map_one]) hd
  obtain ⟨σ,hχ,hσ,ht⟩ := A.translation_in_kernel χ j (Pi.single i 1)
  have hr : red j l ᵥ* A.linear j c = red j l := by
    change red j l ᵥ* redMat j (A.ρ c) = _
    rw [← red_vecMul, hl]
  have hei : red j l i = 1 := by
    change PadicInt.toZModPow j (l i) = 1
    rw [hi, map_one]
  let d := (A.translations j).index
  have he : red j l ⬝ᵥ delta A c j σ = ((4*d : ℕ) : ZMod (2 ^ j)) := by
    rw [delta_eq A hc hσ, dotProduct_add, dotProduct_mulVec, hr,
      ht, dotProduct_smul, dotProduct_single_one, hei, Nat.smul_one_eq_cast]
    dsimp only [d]
    push_cast
    ring
  refine ⟨σ,hχ,hσ,?_⟩
  let m := addOrderOf (delta A c j σ)
  have he' : ((4*d*m : ℕ) : ZMod (2 ^ j)) = 0 := by
    rw [mul_comm, Nat.cast_mul, ← he, ← nsmul_eq_mul, ← dotProduct_smul,
      show m • delta A c j σ = 0 from addOrderOf_nsmul_eq_zero _, dotProduct_zero]
  exact dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp he')
    (mul_dvd_mul_right (mul_dvd_mul_left 4 hb) m)

/-- Two individually attained order bounds can be attained together.
No joint independence of the Kummer images is needed. -/
theorem simultaneous_delta (A' : Action G) (χ : G →* ℤˣ)
    (hd : (A.ρ c).det = -1) (hd' : (A'.ρ c).det = -1) {j B : ℕ}
    (hb : (A.translations j).index ∣ B) (hb' : (A'.translations j).index ∣ B)
    (he : ∀ σ, χ σ = 1 → (A.linear j σ = 1 ↔ A'.linear j σ = 1)) :
    ∃ σ, χ σ = 1 ∧ A.linear j σ = 1 ∧ A'.linear j σ = 1 ∧
      Large j B (delta A c j σ) ∧ Large j B (delta A' c j σ) := by
  obtain ⟨σ,hσχ,hσ,hx⟩ := large_single A hc χ hd hb
  obtain ⟨τ,hτχ,hτ',hy⟩ := large_single A' hc χ hd' hb'
  have hσ' := (he σ hσχ).mp hσ
  have hτ := (he τ hτχ).mpr hτ'
  by_cases hx' : Large j B (delta A' c j σ)
  · exact ⟨σ,hσχ,hσ,hσ',hx,hx'⟩
  by_cases hy' : Large j B (delta A c j τ)
  · exact ⟨τ,hτχ,hτ,hτ',hy',hy⟩
  refine ⟨σ * τ, by rw [map_mul, hσχ, hτχ, one_mul], by rw [map_mul, hσ, hτ, one_mul],
    by rw [map_mul, hσ', hτ', one_mul], ?_, ?_⟩
  · rw [delta_mul A hc hσ hτ]
    exact large_add hx hy'
  · rw [delta_mul A' hc hσ' hτ', add_comm]
    exact large_add hy hx'

/-- The square acts trivially on the linear part, hence gives the same
translation on every preimage of the point. -/
theorem delta_order {P : Type*} [AddCommGroup P] (D : DivisionTower G P)
    {j B : ℕ} {σ : G} (hσ : D.action.linear j σ = 1)
    (hd : Large j B (delta D.action c j σ)) (X : P) (hX : (2 ^ j : ℕ) • X = D.R) :
    2 ^ j ∣ 4 * B * addOrderOf (D.act ((c * σ) * (c * σ)) X - X) := by
  let g := (c * σ) * (c * σ)
  have hlin : D.action.linear j g = 1 := by
    rw [show g = (c * σ) * (c * σ) from rfl, map_mul, map_mul, hσ, mul_one,
      ← map_mul, hc, map_one]
  have hf := (D.trivial_on_torsion g j).mp hlin (X - D.point j)
    (by rw [smul_sub, hX, D.division, sub_self])
  rw [map_sub] at hf
  have hh : D.act g X - X = D.tors j (delta D.action c j σ) := by
    change _ = D.tors j (red j (D.z g))
    rw [D.z_spec]
    rw [← sub_add_cancel (D.act g X) (D.act g (D.point j)), hf]
    abel
  change 2 ^ j ∣ 4 * B * addOrderOf (D.act g X - X)
  rw [hh, addOrderOf_injective _ (D.faithful j)]
  exact hd

#print axioms simultaneous_delta
#print axioms delta_order

end PrimeTwists.Descent.Sim
