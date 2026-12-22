import Mathlib

/-! Counting short cubics and their affine points over a prime field. -/
noncomputable section
open Finset
open scoped Classical

namespace TwoMarked.Witness

abbrev Pair (p : ℕ) := ZMod p × ZMod p
abbrev Residue (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

variable {p : ℕ} [Fact p.Prime]

def cubic (c : Pair p) (x : ZMod p) := x^3 + c.1 * x + c.2
def roots (c : Pair p) := univ.filter fun x => cubic c x = 0
def stratum (p : ℕ) [Fact p.Prime] (k : ℕ) : Finset (Pair p) :=
  univ.filter fun c => (roots c).card = k

@[simp] theorem inStratum {k : ℕ} {c : Pair p} :
    c ∈ stratum p k ↔ (roots c).card = k := by simp [stratum]

def fromRoots (r : Pair p) : Pair p :=
  (-(r.1^2 + r.1*r.2 + r.2^2), r.1*r.2*(r.1+r.2))

theorem cubic_fromRoots (r : Pair p) (x : ZMod p) :
    cubic (fromRoots r) x = (x-r.1)*(x-r.2)*(x-(-r.1-r.2)) := by
  simp only [cubic, fromRoots]
  ring

lemma roots_fromRoots (r : Pair p) :
    roots (fromRoots r) = {r.1, r.2, -r.1-r.2} := by
  ext x
  simp [roots, cubic_fromRoots, mul_eq_zero, sub_eq_zero, or_assoc]

lemma countPairs (p : ℕ) [Fact p.Prime] : (univ : Finset (Pair p)).card = p^2 := by
  simp [Pair, ZMod.card, sq]

/-- Count each split cubic by its ordered pairs of distinct roots.
    We only need the lower bound, so may overcount diagonal exceptions. -/
theorem manySplit (p : ℕ) [Fact p.Prime] :
    p^2 ≤ 6 * (stratum p 3).card + 3*p := by
  let d₁ := (univ : Finset (ZMod p)).image fun x => (x,x)
  let d₂ := (univ : Finset (ZMod p)).image fun x => (x,-x-x)
  let d₃ := (univ : Finset (ZMod p)).image fun y => (-y-y,y)
  let D := d₁ ∪ d₂ ∪ d₃
  have hd : D.card ≤ 3*p := by
    have l₁ : d₁.card ≤ p := card_image_le.trans (by simp [ZMod.card])
    have l₂ : d₂.card ≤ p := card_image_le.trans (by simp [ZMod.card])
    have l₃ : d₃.card ≤ p := card_image_le.trans (by simp [ZMod.card])
    unfold D
    exact (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add l₁ l₂)) l₃).trans (by omega))
  let U := (univ : Finset (Pair p)) \ D
  have huh (r : Pair p) (hr : r ∈ U) :
      fromRoots r ∈ stratum p 3 ∧ r ∈ (roots (fromRoots r)).offDiag := by
    obtain ⟨x,y⟩ := r
    have hx := (mem_sdiff.mp hr).2
    have hxy : x ≠ y := by
      rintro rfl
      exact hx (by simp [D, d₁])
    have hxx : x ≠ -x-y := by
      intro he
      have ey : y = -x-x := by linear_combination he
      exact hx (by rw [ey]; simp [D, d₂])
    have hyy : y ≠ -x-y := by
      intro he
      have ex : x = -y-y := by linear_combination he
      exact hx (by rw [ex]; simp [D, d₃])
    simp [roots_fromRoots, mem_offDiag, hxy, hxx, hyy]
  have hU : U.card ≤ 6 * (stratum p 3).card := by
    rw [card_eq_sum_card_fiberwise (f := fromRoots) (t := stratum p 3)
      (fun r hr => (huh r hr).1)]
    conv_rhs => rw [Nat.mul_comm, ← sum_const_nat (f := fun _ => 6) (s := stratum p 3)
      (fun _ _ => rfl)]
    apply sum_le_sum
    intro c hc
    have hs : {r ∈ U | fromRoots r = c} ⊆ (roots c).offDiag := by
      intro r hr
      obtain ⟨h₁, rfl⟩ := mem_filter.mp hr
      exact (huh r h₁).2
    exact (card_le_card hs).trans (by rw [offDiag_card, inStratum.mp hc])
  have hh : U.card + D.card = p^2 :=
    (card_sdiff_add_card_eq_card (subset_univ D)).trans (countPairs p)
  omega

theorem rootIncidence (p : ℕ) [Fact p.Prime] :
    ∑ c : Pair p, (roots c).card = p^2 := by
  have h (u x : ZMod p) :
      ∑ v : ZMod p, (if cubic (u,v) x = 0 then 1 else 0 : ℕ) = 1 := by
    have hc (v : ZMod p) : cubic (u,v) x = 0 ↔ v = -(x^3 + u*x) := by
      simp only [cubic, add_eq_zero_iff_neg_eq, eq_comm]
    simp [hc]
  rw [Fintype.sum_prod_type]
  simp only [roots, card_filter]
  conv_lhs =>
    arg 2; ext u
    rw [sum_comm]
  simp [h, ZMod.card, sq]

/-- Total root incidence equals the number of monic short cubics.
    Each split separable cubic therefore forces at least two rootless cubics. -/
theorem manyIrred (p : ℕ) [Fact p.Prime] :
    2 * (stratum p 3).card ≤ (stratum p 0).card := by
  have h (c : Pair p) : 1 + 2*(if (roots c).card = 3 then 1 else 0) ≤
      (roots c).card + (if (roots c).card = 0 then 1 else 0) := by
    split_ifs <;> omega
  have hh := sum_le_sum (s := univ) (fun c _ => h c)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul,
    mul_one, countPairs, rootIncidence] at hh
  unfold stratum
  omega

def affine (c : Pair p) : Finset (Pair p) := univ.filter fun z => z.2^2 = cubic c z.1

def twist (d : ZMod p) (c : Pair p) : Pair p := (d^2*c.1, d^3*c.2)

theorem twist_eval (d : ZMod p) (c : Pair p) (x : ZMod p) :
    cubic (twist d c) (d*x) = d^3 * cubic c x := by
  unfold cubic twist
  dsimp
  ring

lemma twisted_roots {d : ZMod p} (hd : d ≠ 0) (c : Pair p) :
    (roots (twist d c)).card = (roots c).card := by
  symm
  refine card_bij (fun x _ => d*x) ?_ ?_ ?_
  · intro x hx
    simpa [roots, twist_eval, hd] using (show cubic c x = 0 by simpa [roots] using hx)
  · exact fun x _ y _ e => mul_left_cancel₀ hd e
  · intro y hy
    refine ⟨d⁻¹*y, ?_, mul_inv_cancel_left₀ hd y⟩
    have h : cubic (twist d c) (d * (d⁻¹*y)) = 0 := by
      rw [mul_inv_cancel_left₀ hd]
      simpa [roots] using hy
    rw [twist_eval] at h
    simpa [roots, hd] using h

lemma twist_perm {d : ZMod p} (hd : d ≠ 0) (k : ℕ) :
    ∑ c ∈ stratum p k, (affine (twist d c)).card =
      ∑ c ∈ stratum p k, (affine c).card := by
  refine sum_bij (fun c _ => twist d c) ?_ ?_ ?_ (fun _ _ => rfl)
  · simpa only [inStratum, twisted_roots hd] using
      (show ∀ c ∈ stratum p k, c ∈ stratum p k from fun _ h => h)
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    simpa [twist, hd] using h
  · rintro ⟨u,v⟩ h
    refine ⟨twist d⁻¹ (u,v), ?_, ?_⟩
    · simpa only [inStratum, twisted_roots (inv_ne_zero hd)] using h
    · simp [twist, hd]

lemma affine_sum (c : Pair p) :
    (affine c).card = ∑ x : ZMod p, {y : ZMod p | y^2 = cubic c x}.toFinset.card := by
  unfold affine
  rw [card_filter, Fintype.sum_prod_type]
  simp only [Set.toFinset_ofPred, card_filter]

lemma twist_affine (hp : p ≠ 2) {d : ZMod p}
    (hd : quadraticChar (ZMod p) d = -1) (c : Pair p) :
    (affine (twist d c)).card + (affine c).card = p*2 := by
  have hne : d ≠ 0 := by rintro rfl; simp at hd
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let f := fun x : ZMod p => {y : ZMod p | y^2 = cubic (twist d c) x}.toFinset.card
  have hmul : ∑ x, f x = ∑ x, f (d*x) := by
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft₀ d hne) _ _ (fun x => rfl)
  rw [affine_sum,affine_sum, hmul, ← sum_add_distrib]
  have h (x : ZMod p) : f (d*x) + {y : ZMod p | y^2 = cubic c x}.toFinset.card = 2 := by
    unfold f
    zify
    rw [quadraticChar_card_sqrts hchar, quadraticChar_card_sqrts hchar,
        twist_eval, map_mul, map_pow, hd]
    ring
  exact (sum_const_nat (m := 2) (fun x _ => h x)).trans (by simp [ZMod.card])

/-- Quadratic twisting preserves the root count and gives exactly p affine points
    on average on each root-count stratum. -/
theorem meanAffine (hp : p ≠ 2) (k : ℕ) :
    ∑ c ∈ stratum p k, (affine c).card = (stratum p k).card*p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one hchar
  have hne : d ≠ 0 := by rintro rfl; simp at hd
  have h := sum_congr (s₁ := stratum p k) rfl (fun c _ => twist_affine hp hd c)
  rw [sum_add_distrib, twist_perm hne, sum_const, smul_eq_mul, ← mul_assoc] at h
  omega

end TwoMarked.Witness
