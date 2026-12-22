import Mathlib

/-! # Moving-modulus upper estimates via disjoint integral shear images

The modulus-dependent estimate is deliberately one-sided.  The lattice boxes
need no projection-volume inequality.  Each count is pointwise and finite.
-/
open Finset
noncomputable section
namespace TwoMarked.RealCount

variable {m : ℕ} [NeZero m]

def cosetInterval (U : ℝ) (r : ZMod m) : Finset ℤ :=
  (Icc (-⌊U⌋) ⌊U⌋).filter fun z => (z : ZMod m) = r

omit [NeZero m] in
theorem mem_cosetInterval {U : ℝ} {r : ZMod m} {z : ℤ} :
    z ∈ cosetInterval U r ↔ |(z : ℝ)| ≤ U ∧ (z : ZMod m) = r := by
  rw [cosetInterval, mem_filter, mem_Icc, abs_le, ← neg_le, ← Int.le_floor]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨neg_le.mpr (by simpa using (Int.le_floor.mp (show -z ≤ ⌊U⌋ by omega))), h2⟩, h3⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    have h : -z ≤ ⌊U⌋ := Int.le_floor.mpr (by simpa using (neg_le.mp h1))
    exact ⟨⟨by omega,h2⟩,h3⟩

/-- Translating by all m offsets gives disjoint integers in a wider interval. -/
theorem cosetInterval_bound (U : ℝ) (r : ZMod m) (hU : (m : ℝ) ≤ U) :
    ((cosetInterval U r).card : ℝ) * m ≤ 3 * U := by
  let S := cosetInterval U r
  have h0 : 0 ≤ ⌊U⌋ := Int.floor_nonneg.mpr ((Nat.cast_nonneg _).trans hU)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : S.card * m ≤ (Icc (-⌊U⌋) (⌊U⌋ + m - 1)).card := by
    have hcard : S.card*m = (S ×ˢ (univ : Finset (ZMod m))).card := by
      rw [card_product, card_univ, ZMod.card]
    rw [hcard]
    apply card_le_card_of_injOn (fun p : ℤ × ZMod m => p.1 + p.2.val)
    · rintro ⟨z,u⟩ hz
      have hi := mem_Icc.mp (mem_filter.mp (mem_product.mp hz).1).1
      have hu := u.val_lt
      change z + u.val ∈ Icc _ _
      rw [mem_Icc]
      omega
    · rintro ⟨z,u⟩ hz ⟨w,v⟩ hw he
      change z + u.val = w + v.val at he
      have hi : (z : ZMod m) = r := (mem_filter.mp (mem_product.mp hz).1).2
      have hj : (w : ZMod m) = r := (mem_filter.mp (mem_product.mp hw).1).2
      have hf := congrArg (fun t : ℤ => (t : ZMod m)) he
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hi, hj,
        add_right_inj] at hf
      subst v
      rw [add_right_cancel he]
  rw [Int.card_Icc] at ht
  have hi : ((S.card : ℤ) * m) ≤ 2*⌊U⌋ + m := by
    rw [← Nat.cast_mul]
    omega
  have hr : (S.card : ℝ)*m ≤ 2*(⌊U⌋ : ℝ) + m := by exact_mod_cast hi
  change (S.card : ℝ)*m ≤ 3*U
  linarith [Int.floor_le U]

variable {I : Type} [Fintype I] [DecidableEq I]

def rect (U : I → ℝ) (r : I → ZMod m) : Finset (I → ℤ) :=
  Fintype.piFinset (fun i => cosetInterval (U i) (r i))

theorem rect_bound (U : I → ℝ) (r : I → ZMod m) (hU : ∀ i, (m : ℝ) ≤ U i) :
    ((rect U r).card : ℝ) * (m : ℝ)^Fintype.card I ≤
      3^Fintype.card I * ∏ i, U i := by
  rw [rect, Fintype.card_piFinset, Nat.cast_prod]
  have hb : (∏ i, ((cosetInterval (U i) (r i)).card : ℝ)*m) ≤ ∏ i, 3*U i := by
    gcongr ∏ i, ?_ with i
    exact cosetInterval_bound _ _ (hU i)
  simpa only [prod_mul_distrib, prod_const, card_univ] using hb

def residueBox (U : I → ℝ) (A : Finset (I → ZMod m)) : Finset (I → ℤ) :=
  A.biUnion (rect U)

omit [NeZero m] in
theorem mem_residueBox (U : I → ℝ) (A : Finset (I → ZMod m)) (v : I → ℤ) :
    v ∈ residueBox U A ↔ (∀ i, |(v i : ℝ)| ≤ U i) ∧ (fun i => (v i : ZMod m)) ∈ A := by
  simp only [residueBox, mem_biUnion, rect, Fintype.mem_piFinset, mem_cosetInterval]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨fun i => (h i).1, (funext fun i => (h i).2).symm ▸ hr⟩
  · exact fun ⟨hu,hv⟩ => ⟨_,hv,fun i => ⟨hu i,rfl⟩⟩

theorem residueBox_bound (U : I → ℝ) (A : Finset (I → ZMod m)) (hU : ∀ i, (m : ℝ) ≤ U i) :
    ((residueBox U A).card : ℝ) ≤
      A.card / (m : ℝ)^Fintype.card I * (3^Fintype.card I * ∏ i, U i) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((∑ r ∈ A, (rect U r).card : ℕ) : ℝ) * (m : ℝ)^Fintype.card I :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ = ∑ r ∈ A, ((rect U r).card : ℝ)*(m : ℝ)^Fintype.card I := by
      rw [Nat.cast_sum, sum_mul]
    _ ≤ ∑ _ ∈ A, 3^Fintype.card I * ∏ i, U i := sum_le_sum (fun r _ => rect_bound U r hU)
    _ = _ := by rw [sum_const, nsmul_eq_mul]





/-- The four entries are the dyadic exponents of the Cartan parameters. -/
abbrev Shape := Fin 4 → ℕ

def D (j : Shape) : ℕ := ∏ i, 2 ^ j i

def shears (j : Shape) : Finset Shape :=
  Fintype.piFinset fun i => range ((2 ^ j i)^2)

theorem shears_card (j : Shape) : (shears j).card = D j ^ 2 := by
  rw [shears, Fintype.card_piFinset, D]
  simp only [card_range, prod_pow]

theorem D_one (j : Shape) : (1 : ℝ) ≤ D j := by
  have h : 0 < D j := by unfold D; positivity
  exact_mod_cast h

theorem sum_inv_D (J : Finset Shape) : ∑ j ∈ J, (D j : ℝ)⁻¹ ≤ 16 := by
  let t (i : Fin 4) := J.image (fun j => j i)
  have hs : J ⊆ Fintype.piFinset t := by
    intro j hj
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hj
  apply (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
  have hsum : ∀ i, ∑ n ∈ t i, ((2 : ℝ) ^ n)⁻¹ ≤ 2 := by
    intro i
    have h := hasSum_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    have hb := h.summable.sum_le_tsum (t i) (by intros; positivity)
    rw [h.tsum_eq] at hb
    norm_num [inv_pow] at hb
    simpa only [one_div, inv_pow] using hb
  simp only [D, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, ← prod_inv_distrib]
  rw [← prod_univ_sum t (fun (_ : Fin 4) (n : ℕ) => ((2:ℝ)^n)⁻¹)]
  calc
    _ ≤ ∏ _ : Fin 4, (2 : ℝ) := by
      gcongr ∏ i, ?_ with i
      exact hsum i
    _ = 16 := by norm_num

/-- Distinct shear images have an automatic D² divisor. -/
theorem shear_bound {X : Type} (j : Shape) (S : Finset X)
    (U : I → ℝ) (A : Finset (I → ZMod m)) (hU : ∀ i, (m : ℝ) ≤ U i)
    (lift : X × Shape → (I → ℤ))
    (hmem : ∀ x ∈ S, ∀ n ∈ shears j, ∀ i, |(lift (x,n) i : ℝ)| ≤ U i)
    (htest : ∀ x ∈ S, ∀ n ∈ shears j, (fun i => (lift (x,n) i : ZMod m)) ∈ A)
    (hinj : Set.InjOn lift ↑(S ×ˢ shears j)) :
    (S.card : ℝ) * (D j : ℝ)^2 ≤
      A.card / (m : ℝ)^Fintype.card I * (3^Fintype.card I * ∏ i, U i) := by
  apply le_trans _ (residueBox_bound U A hU)
  have hm : Set.MapsTo lift ↑(S ×ˢ shears j) ↑(residueBox U A) := by
    rintro ⟨x,n⟩ h
    obtain ⟨hx,hn⟩ := mem_product.mp h
    exact (mem_residueBox _ _ _).mpr ⟨hmem x hx n hn,htest x hx n hn⟩
  have h := card_le_card_of_injOn lift hm hinj
  rw [card_product, shears_card] at h
  exact_mod_cast h

/-- The shape tail for missing representatives needs only the unrestricted box bound. -/
theorem tail_bound (J : Finset Shape) (N : Shape → ℝ) {L V : ℝ}
    (hL : 0 < L) (hV : 0 ≤ V)
    (hmiss : ∀ j ∈ J, L ≤ D j)
    (h0 : ∀ j ∈ J, 0 ≤ N j)
    (hbox : ∀ j ∈ J, N j * (D j : ℝ)^2 ≤ V) :
    (∑ j ∈ J, N j) ≤ V/L * 16 := by
  calc
    _ ≤ ∑ j ∈ J, V/L * (D j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hd := hL.trans_le (hmiss j hj)
      rw [← div_eq_mul_inv, le_div_iff₀ hd, le_div_iff₀ hL]
      apply le_trans _ (hbox j hj)
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmiss j hj) (mul_nonneg (h0 j hj) hd.le)
    _ ≤ V/L * 16 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_D J) (by positivity)

/-- A uniform moving-modulus upper bound suffices in the union estimates.
One charges the unrestricted count when the smallest width is too small. -/
theorem moving_upper (J : Finset Shape) (N : Shape → ℝ) {R V ρ m : ℝ}
    (hR : 0 < R) (hV : 0 ≤ V) (hρ : 0 ≤ ρ) (hm : 0 ≤ m)
    (h0 : ∀ j ∈ J, 0 ≤ N j)
    (hbox : ∀ j ∈ J, N j * (D j : ℝ)^2 ≤ V)
    (hres : ∀ j ∈ J, m * D j ≤ R → N j * (D j : ℝ)^2 ≤ ρ*V) :
    (∑ j ∈ J, N j) ≤ (ρ + m/R) * V * 16 := by
  calc
    _ ≤ ∑ j ∈ J, (ρ+m/R)*V * (D j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hd := D_one j
      have hp : 0 < (D j : ℝ) := by linarith
      rw [← div_eq_mul_inv, le_div_iff₀ hp, add_mul]
      by_cases small : m * D j ≤ R
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply le_trans _ (hres j hj small)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le hd) (h0 j hj)
      · apply le_add_of_nonneg_of_le (by positivity)
        have hc : (D j : ℝ)⁻¹ ≤ m / R := by
          rw [← one_div, div_le_div_iff₀ hp hR, one_mul]
          exact le_of_not_ge small
        apply le_trans _ (mul_le_mul_of_nonneg_right hc hV)
        rw [mul_comm (_⁻¹), ← div_eq_mul_inv, le_div_iff₀ hp, mul_assoc, ← pow_two]
        exact hbox j hj
    _ ≤ (ρ+m/R)*V*16 := by rw [← mul_sum]; gcongr; exact sum_inv_D J

end TwoMarked.RealCount

