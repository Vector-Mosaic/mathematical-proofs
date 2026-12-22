import Mathlib

/-!
# Counting cubic multiplication pencils in reduced boxes

A pencil is encoded by its two symmetric matrices with six integral
coordinates each. The shape count is for one bin of two projected
ring-basis lengths and three scaled ideal-basis lengths. We account for
small widths even at the edge of the box. Three independent triangular
shears suffice. No assumption on the frequency of fields or classes is
used here.
-/

noncomputable section
namespace TwoMarked.FieldTail

open Finset
open scoped Classical

/-- Ordered upper triangular entries 11,12,13,22,23,33. -/
abbrev Six := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev Pencil := Six × Six
abbrev Shear := ℕ × ℕ × ℕ

def coeff (w : ℝ) := Icc (-(⌊w⌋₊ : ℤ)) (⌊w⌋₊ : ℤ)

def mat (a c d e : ℝ) : Finset Six :=
  coeff (c^2/a) ×ˢ coeff (c*d/a) ×ˢ coeff (c*e/a) ×ˢ
  coeff (d^2/a) ×ˢ coeff (d*e/a) ×ˢ coeff (e^2/a)

def pencils (a b c d e : ℝ) : Finset Pencil := mat a c d e ×ˢ mat b c d e

def shears (c d e : ℝ) : Finset Shear :=
  range (⌊d/c⌋₊ + 1) ×ˢ range (⌊e/c⌋₊ + 1) ×ˢ range (⌊e/d⌋₊ + 1)

lemma mem_coeff {z : ℤ} {w : ℝ} (hw : 0 ≤ w) :
    z ∈ coeff w ↔ |(z : ℝ)| ≤ w := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    ← Nat.le_floor_iff hw, coeff, mem_Icc]
  omega

lemma coeff_size (w : ℝ) (hw : 0 ≤ w) :
    ((coeff w).card : ℝ) ≤ 3 * max 1 w := by
  have h : (coeff w).card = 2 * ⌊w⌋₊ + 1 := by
    rw [coeff, Int.card_Icc]
    omega
  rw [h]
  push_cast
  linarith [le_max_left (1 : ℝ) w, le_max_right (1 : ℝ) w, Nat.floor_le hw]

lemma mat_size {a c d e : ℝ} (ha : 0 < a) (hc : 0 < c) (hcd : c ≤ d) (hde : d ≤ e)
    (hce : a ≤ c*e) (hdd : a ≤ d^2) :
    ((mat a c d e).card : ℝ) ≤
      3^6 * (max 1 (c^2/a) * max 1 (c*d/a)) * ((c*e) * (d^2) * (d*e) * e^2 / a^4) := by
  have hd := hc.trans_le hcd
  have he := hd.trans_le hde
  have hde' : a ≤ d*e := hce.trans (by gcongr)
  have hee : a ≤ e^2 := hdd.trans (by gcongr)
  simp only [mat, card_product, Nat.cast_mul]
  have g (w : ℝ) (hw : a ≤ w) : ((coeff (w/a)).card : ℝ) ≤ 3 * (w/a) := by
    have h : 1 ≤ w/a := (one_le_div ha).mpr hw
    simpa only [max_eq_right h] using coeff_size _ (zero_le_one.trans h)
  calc
    _ ≤ 3*max 1 (c^2/a) * (3*max 1 (c*d/a) * (3*(c*e/a) *
        (3*(d^2/a) * (3*(d*e/a) * (3*(e^2/a)))))) := by
      gcongr 1
      · exact coeff_size _ (by positivity)
      gcongr 1
      · exact coeff_size _ (by positivity)
      gcongr 1
      · exact g _ hce
      gcongr 1
      · exact g _ hdd
      gcongr 1
      · exact g _ hde'
      · exact g _ hee
    _ = _ := by ring

/-- Pair the 11-entry of one matrix with the 12-entry of the other.
Each such pair loses at most e/c from rounding both widths up to one. -/
lemma pair_round {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hae : a ≤ c*e) (hbe : b ≤ c*e) (hab : a*b ≤ c*d*e) :
    max 1 (c^2/a) * max 1 (c*d/b) ≤ c^2*d*e/(a*b) := by
  have hc := lt_of_lt_of_le zero_lt_one hc1
  have hd := hc.trans_le hcd
  have he := hd.trans_le hde
  rcases max_choice 1 (c^2/a) with h|h <;>
    rcases max_choice 1 (c*d/b) with k|k <;> rw [h,k] <;> field_simp
  · exact hab.trans (by gcongr; nlinarith)
  · exact hae
  · exact hbe.trans (by gcongr)
  · exact hcd.trans hde

lemma shears_size {c d e : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    (e/c)^2 ≤ ((shears c d e).card : ℝ) := by
  simp only [shears, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ = (d/c) * ((e/c) * (e/d)) := by field_simp
    _ ≤ _ := by
      gcongr <;> exact (Nat.lt_floor_add_one _).le

/-- The width data in one bin after dividing the two quotient lengths a,b
by a fixed constant to accommodate all shears. -/
structure Shape (K Y : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  ha : 0 < a
  hab : a ≤ b
  hc : 1 ≤ c
  hcd : c ≤ d
  hde : d ≤ e
  hsmall : a*b ≤ c*d*e
  hlarge : c*d*e ≤ K*(a*b)
  hdisc : (c*d*e)^2 ≤ K*Y
  hce : b ≤ c*e
  hdd : b ≤ d^2

namespace Shape
variable {K Y : ℝ} (s : Shape K Y)

def forms := pencils s.a s.b s.c s.d s.e
def shifts := shears s.c s.d s.e

theorem volume (hk : 0 < K) (hy : 0 < Y) :
    (s.forms.card : ℝ) ≤ (3^12*K^7*Y) * (s.shifts.card : ℝ) := by
  have ha := s.ha
  have hb := s.ha.trans_le s.hab
  have hc := lt_of_lt_of_le zero_lt_one s.hc
  have hd := hc.trans_le s.hcd
  have he := hd.trans_le s.hde
  have hae := s.hab.trans s.hce
  have had := s.hab.trans s.hdd
  have pa := mat_size ha hc s.hcd s.hde hae had
  have pb := mat_size hb hc s.hcd s.hde s.hce s.hdd
  have p₁ := pair_round ha hb s.hc s.hcd s.hde hae s.hce s.hsmall
  have p₂ := pair_round hb ha s.hc s.hcd s.hde s.hce hae
    ((mul_comm s.b s.a).le.trans s.hsmall)
  have g := mul_le_mul pa pb (Nat.cast_nonneg _) (by positivity)
  let width := s.c*s.e*s.d^2*(s.d*s.e)*s.e^2
  rw [forms, pencils, card_product, Nat.cast_mul]
  refine g.trans ?_
  calc
    _ = 3^12 * ((max 1 (s.c^2/s.a)*max 1 (s.c*s.d/s.b)) *
                 (max 1 (s.c^2/s.b)*max 1 (s.c*s.d/s.a))) *
                 (width/s.a^4 * (width/s.b^4)) := by unfold width; ring
    _ ≤ 3^12 * ((s.c^2*s.d*s.e/(s.a*s.b)) * (s.c^2*s.d*s.e/(s.b*s.a))) *
                 (width/s.a^4 * (width/s.b^4)) := by
      have : 0 < width := by unfold width; positivity
      gcongr
    _ = 3^12*((s.c*s.d*s.e)/(s.a*s.b))^6*(s.c*s.d*s.e)^2*(s.e/s.c)^2 := by
      unfold width
      field_simp
    _ ≤ 3^12*K^6*(K*Y)*(s.shifts.card : ℝ) := by
      have h1 := (div_le_iff₀ (mul_pos ha hb)).mpr s.hlarge
      have h2 := s.hdisc
      have h3 : (s.e/s.c)^2 ≤ (s.shifts.card : ℝ) := shears_size hc hd he
      gcongr
    _ = _ := by ring

/-- The only arithmetic prerequisites here are the entry bounds after
shearing and the one-to-one encoding, in addition to the shape hypotheses. -/
theorem count {ι : Type*} (S : Finset ι) (hk : 0 < K) (hy : 0 < Y)
    (encode : ι × Shear → Pencil)
    (hmem : Set.MapsTo encode ↑(S ×ˢ s.shifts) ↑s.forms)
    (hinj : Set.InjOn encode ↑(S ×ˢ s.shifts)) :
    (S.card : ℝ) ≤ 3^12*K^7*Y := by
  have h : (↑((S ×ˢ s.shifts).card) : ℝ) ≤ s.forms.card := by
    exact_mod_cast card_le_card_of_injOn encode hmem hinj
  rw [card_product, Nat.cast_mul] at h
  have hs : 0 < (s.shifts.card : ℝ) := by
    have hc := lt_of_lt_of_le zero_lt_one s.hc
    have hd := hc.trans_le s.hcd
    have he := hd.trans_le s.hde
    exact lt_of_lt_of_le (by positivity : 0 < (s.e/s.c)^2) (shears_size hc hd he)
  exact (le_of_mul_le_mul_right (h.trans (s.volume hk hy)) hs)

end Shape

/-- Collect finitely many bins, preserving the original index set. -/
theorem countBins {K Y : ℝ} (hk : 0 < K) (hy : 0 < Y)
    {ι B : Type*} (S : Finset ι) (bins : Finset B) (bin : ι → B)
    (hbin : ∀ i ∈ S, bin i ∈ bins)
    (fit : ∀ b ∈ bins, ∃ (s : Shape K Y) (f : ι × Shear → Pencil),
        Set.MapsTo f ↑(S.filter (fun i => bin i = b) ×ˢ s.shifts) ↑s.forms ∧
        Set.InjOn f ↑(S.filter (fun i => bin i = b) ×ˢ s.shifts)) :
    (S.card : ℝ) ≤ bins.card * (3^12*K^7*Y) := by
  calc
    (S.card : ℝ) = ∑ b ∈ bins, ((S.filter fun i => bin i = b).card : ℝ) := by
      simpa using (sum_fiberwise_of_maps_to hbin (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _ ∈ bins, 3^12*K^7*Y := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨s,f,hmem,hinj⟩ := fit b hb
      exact s.count _ hk hy f hmem hinj
    _ = _ := by simp

end TwoMarked.FieldTail
