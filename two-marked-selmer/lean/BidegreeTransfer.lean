import Mathlib

/-!
# Finite transference for congruence boxes

We use orthogonality on (ℤ/m)ⁿ.  The Fourier coefficients of the
indicator of a small solution box are large on the sum of the
annihilator and a small integer box.  Bounding the fibres of addition
by short integral dual vectors then gives the required estimate.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {m : ℕ}

abbrev Residue (ι : Type) (m : ℕ) := ι → ZMod m

def reduce (m : ℕ) (u : ι → ℤ) : Residue ι m := fun i => u i

def dot (x y : Residue ι m) : ZMod m := ∑ i, x i * y i

lemma dot_add (x y z : Residue ι m) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_sub (x y z : Residue ι m) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, sum_sub_distrib]

omit [Fintype ι] in
lemma reduce_sub (u v : ι → ℤ) : reduce m (u-v) = reduce m u - reduce m v := by
  ext i
  simp [reduce]

lemma dot_reduce (u v : ι → ℤ) :
    dot (reduce m u) (reduce m v) = ((∑ i, u i * v i : ℤ) : ZMod m) := by
  simp [dot, reduce]

variable [NeZero m]

theorem orthogonal (x : Residue ι m) :
    ∑ y : Residue ι m, ZMod.stdAddChar (dot x y) =
      if x = 0 then ((m : ℂ)^Fintype.card ι) else 0 := by
  by_cases hx : x = 0
  · subst x
    simp [dot, AddChar.map_zero_eq_one, ZMod.card]
  simp only [hx, ite_false]
  have hx' : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  obtain ⟨i,hi⟩ := hx'
  have hu : ZMod.stdAddChar (x i) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))]
    exact fun e => hi (ZMod.injective_stdAddChar e)
  have hs := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod m) : Residue ι m))
    (fun y => ZMod.stdAddChar (dot x y))
  have hd : dot x (Pi.single i (1 : ZMod m) : Residue ι m) = x i := by
    simp [dot, Pi.single_apply]
  simp only [Equiv.coe_addRight, dot_add, hd, AddChar.map_add_eq_mul, ← sum_mul] at hs
  exact (mul_eq_zero.mp (by rw [mul_sub, hs, mul_one, sub_self] :
    (∑ y : Residue ι m, ZMod.stdAddChar (dot x y)) * (ZMod.stdAddChar (x i) - 1) = 0)).resolve_right
      (sub_ne_zero.mpr hu)

noncomputable def coeff (A : Finset (Residue ι m)) (y : Residue ι m) : ℂ :=
  ∑ x ∈ A, ZMod.stdAddChar (dot x y)

theorem parseval (A : Finset (Residue ι m)) :
    ∑ y : Residue ι m, Complex.normSq (coeff A y) =
      A.card * (m : ℝ)^Fintype.card ι := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, coeff, map_sum, sum_mul, mul_sum,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← dot_sub]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, ((m : ℂ)^Fintype.card ι) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [sum_comm]
      simp [orthogonal, sub_eq_zero, hx]
    _ = _ := by simp

lemma small_phase {k : ℤ} (h : 6 * |k| ≤ (m : ℤ)) :
    1 / 2 ≤ (ZMod.stdAddChar (k : ZMod m)).re := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hk : 6 * |(k : ℝ)| ≤ (m : ℝ) := by exact_mod_cast h
  rw [ZMod.stdAddChar_coe]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (m : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs, ← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (div_le_iff₀ hm).mpr
  nlinarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]


lemma large_spectrum_card (A B : Finset (Residue ι m))
    (h : ∀ x ∈ A, ∀ y ∈ B, 1/2 ≤ (ZMod.stdAddChar (dot x y)).re) :
    A.card * B.card ≤ 4 * m ^ Fintype.card ι := by
  have h₀ : ∀ y ∈ B, (A.card : ℝ)^2 ≤ 4 * Complex.normSq (coeff A y) := by
    intro y hy
    have h₁ : (A.card : ℝ)/2 ≤ (coeff A y).re := by
      rw [coeff, Complex.re_sum]
      simpa [div_eq_mul_inv] using sum_le_sum (s := A) (fun x hx => h x hx y hy)
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (coeff A y).im, show (0:ℝ) ≤ A.card by positivity]
  have h₂ := sum_le_sum h₀
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h₂
  have h₃ : ∑ y ∈ B, Complex.normSq (coeff A y) ≤ (A.card : ℝ) * m^Fintype.card ι := by
    rw [← parseval]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Complex.normSq_nonneg _
  by_cases hne : A.card = 0
  · simp [hne]
  have hpos : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hne
  have e : (A.card : ℝ) * B.card ≤ 4 * (m:ℝ)^Fintype.card ι := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith
  exact_mod_cast e

lemma small_dot {U R : ℕ} {u t : ι → ℤ} (hu : ∀ i, |u i| ≤ (U : ℤ))
    (ht : ∀ i, |t i| ≤ (R : ℤ)) (hs : 6 * Fintype.card ι * U * R ≤ m) :
    1 / 2 ≤ (ZMod.stdAddChar (dot (reduce m u) (reduce m t))).re := by
  rw [dot_reduce]
  apply small_phase
  have hdot : |∑ i, u i * t i| ≤ (Fintype.card ι : ℤ) * (U : ℤ) * R := by
    calc
      _ ≤ ∑ i, |u i * t i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (U : ℤ) * R := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hu i) (ht i) (abs_nonneg _) (by positivity)
      _ = _ := by simp [mul_assoc]
  rw [← Nat.cast_le (α := ℤ)] at hs
  push_cast at hs
  linarith


omit [Fintype ι] [NeZero m] in
lemma reduce_inj {u v : ι → ℤ} (he : reduce m u = reduce m v)
    (huv : ∀ i, |u i - v i| < (m : ℤ)) : u = v := by
  funext i
  have h : (m : ℤ) ∣ u i - v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by have := abs_lt.mp (huv i); omega))

variable [DecidableEq ι]

def octant (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (0 : ℤ) R

lemma mem_octant {t : ι → ℤ} {R : ℕ} :
    t ∈ octant ι R ↔ ∀ i, 0 ≤ t i ∧ t i ≤ R := by
  simp [octant, Fintype.mem_piFinset]

@[simp] lemma card_octant (R : ℕ) :
    (octant ι R).card = (R+1)^Fintype.card ι := by
  simp [octant, Fintype.card_piFinset]

/-- D can be any finite set containing all short integral representatives
of differences in the dual residue set G. -/
theorem box_bound (A : Finset (ι → ℤ)) (G : Finset (Residue ι m))
    (D : Finset (ι → ℤ)) {U R : ℕ}
    (ha : ∀ u ∈ A, ∀ i, |u i| ≤ (U : ℤ))
    (hg : ∀ u ∈ A, ∀ g ∈ G, dot (reduce m u) g = 0)
    (hd : ∀ v : ι → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
      ∀ g ∈ G, ∀ g' ∈ G, reduce m v = g - g' → v ∈ D)
    (hu : 2 * U < m) (hs : 6 * Fintype.card ι * U * R ≤ m) :
    A.card * (G.card * (R+1)^Fintype.card ι) ≤
      D.card * (4 * m^Fintype.card ι) := by
  let f : Residue ι m × (ι → ℤ) → Residue ι m := fun z => z.1 + reduce m z.2
  let P := G ×ˢ octant ι R
  let B := P.image f
  have hP : G.card * (R+1)^Fintype.card ι ≤ D.card * B.card := by
    rw [← card_octant, ← card_product]
    apply card_le_mul_card_image_of_maps_to (f := f) (fun z hz => mem_image_of_mem f hz)
    intro b hb
    obtain ⟨⟨g₀,t₀⟩,h₀,rfl⟩ := mem_image.mp hb
    obtain ⟨hg₀,ht₀⟩ := mem_product.mp h₀
    apply card_le_card_of_injOn (fun z => z.2 - t₀)
    · rintro ⟨g,t⟩ hz
      obtain ⟨hgt,he⟩ := mem_filter.mp hz
      obtain ⟨hgg,htt⟩ := mem_product.mp hgt
      change t - t₀ ∈ D
      apply hd _ _ g₀ hg₀ g hgg
      · change g + reduce m t = g₀ + reduce m t₀ at he
        rw [reduce_sub, sub_eq_sub_iff_add_eq_add, add_comm _ g, he]
      · intro i
        have h₁ := mem_octant.mp ht₀ i
        have h₂ := mem_octant.mp htt i
        dsimp only at h₁ h₂
        simp only [Pi.sub_apply, abs_le]
        omega
    · rintro ⟨g,t⟩ hgt ⟨k,v⟩ hkv ht
      obtain rfl : t = v := sub_left_inj.mp ht
      have h : g + reduce m t = k + reduce m t :=
        (mem_filter.mp hgt).2.trans (mem_filter.mp hkv).2.symm
      exact Prod.ext (add_right_cancel h) rfl
  have hB : (A.image (reduce m)).card * B.card ≤ 4 * m^Fintype.card ι := by
    apply large_spectrum_card
    intro x hx y hy
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨⟨g,t⟩,hgt,rfl⟩ := mem_image.mp hy
    obtain ⟨hgg,htt⟩ := mem_product.mp hgt
    change 1 / 2 ≤ (ZMod.stdAddChar (dot (reduce m u) (g + reduce m t))).re
    rw [dot_add, hg u hu' g hgg, zero_add]
    exact small_dot (ha u hu') (fun i => by have := mem_octant.mp htt i; dsimp only at this; apply abs_le.mpr; omega) hs
  have hi : Set.InjOn (reduce m) (↑A : Set (ι → ℤ)) := by
    intro u h₁ v h₂ e
    apply reduce_inj e
    intro i
    have := abs_le.mp (ha u h₁ i)
    have := abs_le.mp (ha v h₂ i)
    apply abs_lt.mpr; omega
  rw [card_image_of_injOn hi] at hB
  calc
    _ ≤ A.card * (D.card * B.card) := Nat.mul_le_mul_left _ hP
    _ = D.card * (A.card * B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hB

end TwoMarked.Bidegree
