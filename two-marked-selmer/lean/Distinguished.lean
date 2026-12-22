import Mathlib

/-!
# The labels with a large nodal prime

Spacing in actual integral unimodular columns. We use one large coordinate
of each weighted vector instead of an orthogonal projection. The integer
summand in the three ratios is absorbed in the last completion.
-/

noncomputable section

namespace TwoMarked.Distinguished
open Finset
open scoped Classical

/-- A separated subset of a real interval. The map can be an observable on
an arbitrary finite set. -/
theorem separated {α : Type*} (S : Finset α) (f : α → ℝ)
    {l u δ : ℝ} (hd : 0 < δ) (hlu : l ≤ u)
    (bounds : ∀ x ∈ S, l ≤ f x ∧ f x ≤ u)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |f x - f y|) :
    (S.card : ℝ) ≤ 1 + (u-l)/δ := by
  suffices (S.card : ℝ) * δ ≤ δ + (u-l) by
    rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    linarith
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · simp [h]
      linarith
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image f hs
    have hcard : ((S.erase a).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one ha
    rw [← hcard]
    rcases (S.erase a).eq_empty_or_nonempty with h | ⟨b,hb⟩
    · simp [h, hlu]
    have hbnd : ∀ x ∈ S.erase a, l ≤ f x ∧ f x ≤ u-δ := by
      intro x hx
      obtain ⟨hne,hxs⟩ := mem_erase.mp hx
      have hm := sep x hxs a ha hne
      rw [abs_of_nonpos (sub_nonpos.mpr (hmax x hxs))] at hm
      exact ⟨(bounds x hxs).1, by linarith [(bounds a ha).2]⟩
    have hsmall := ih _ (erase_ssubset ha) (le_trans (hbnd b hb).1 (hbnd b hb).2)
      hbnd (fun x hx y hy hxy =>
        sep x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 hxy)
    linarith

/-- Push a finite count through any map with bounded fibres. -/
theorem byImage {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) {m n : ℝ}
    (hm : 0 ≤ m) (himage : ((S.image f).card : ℝ) ≤ n)
    (hfibre : ∀ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℝ) ≤ m) :
    (S.card : ℝ) ≤ n*m := by
  calc
    (S.card : ℝ) = ∑ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℝ) := by
      simpa using (sum_fiberwise_of_maps_to (s := S) (t := S.image f)
        (g := f) (fun _ hx => mem_image_of_mem _ hx) (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _ ∈ S.image f, m := sum_le_sum hfibre
    _ = ((S.image f).card : ℝ)*m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hm

structure Col where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det : c*b - a*d = 1

namespace Col

def ratio (v : Col) : ℝ := (v.c:ℝ) / v.a

lemma det_real (v : Col) : (v.c:ℝ)*v.b - v.a*v.d = 1 := by
  exact_mod_cast v.det

lemma integer_gap {x : ℤ} (h : x ≠ 0) : 1 ≤ |(x:ℝ)| := by
  exact_mod_cast Int.one_le_abs h

lemma cross {u v : Col} (hu : u.a ≠ 0) (hv : v.a ≠ 0) :
    u.ratio = v.ratio ↔ u.c*v.a = v.c*u.a := by
  unfold ratio
  rw [div_eq_div_iff (by exact_mod_cast hu) (by exact_mod_cast hv)]
  norm_cast

lemma dvd_of_cross {u v : Col} (h : u.c*v.a = v.c*u.a) : u.a ∣ v.a := by
  refine ⟨v.c*u.b - v.a*u.d, ?_⟩
  linear_combination u.b*h - v.a*u.det

lemma aequal {u v : Col} (h : u.c*v.a = v.c*u.a)
    (sign : (0 ≤ u.a ↔ 0 ≤ v.a)) : u.a = v.a := by
  have hn : u.a.natAbs = v.a.natAbs := Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (dvd_of_cross h))
    (Int.natAbs_dvd_natAbs.mpr (dvd_of_cross h.symm))
  rcases Int.natAbs_eq_natAbs_iff.mp hn with e | e
  · exact e
  · omega

lemma fibre_gap {u v : Col} (hu : u.a ≠ 0) (hv : v.a ≠ 0)
    (he : u.ratio = v.ratio) (sign : (0 ≤ u.a ↔ 0 ≤ v.a)) (hne : u ≠ v) :
    |(u.a:ℝ)| ≤ |(u.b:ℝ)-v.b| := by
  have hc := (cross hu hv).mp he
  have ea := aequal hc sign
  rw [← ea] at hc
  have ec := mul_right_cancel₀ hu hc
  have hdb : u.b ≠ v.b := by
    intro eb
    have ed : u.d = v.d := by
      apply mul_left_cancel₀ hu
      have hh := v.det
      rw [← ea, ← ec, ← eb] at hh
      linarith [u.det]
    apply hne
    cases u
    cases v
    simp_all
  have eq : u.b - v.b = u.a * (u.d*v.b - v.d*u.b) := by
    have hd := v.det
    rw [← ea, ← ec] at hd
    linear_combination v.b*u.det - u.b*hd
  have h0 : u.d*v.b - v.d*u.b ≠ 0 := by
    intro h
    rw [h, mul_zero] at eq
    exact hdb (sub_eq_zero.mp eq)
  rw [← Int.cast_sub, eq, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (integer_gap h0)


lemma ratio_gap {u v : Col} {A : ℝ} (hA : 0 < A) (hu : u.a ≠ 0) (hv : v.a ≠ 0)
    (hu' : |(u.a:ℝ)| ≤ 2*A) (hv' : |(v.a:ℝ)| ≤ 2*A)
    (hne : u.ratio ≠ v.ratio) : 1 / (4*A^2) ≤ |u.ratio-v.ratio| := by
  have hc := mt (cross hu hv).mpr hne
  have hi := integer_gap (sub_ne_zero.mpr hc)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul] at hi
  unfold ratio
  rw [div_sub_div _ _ (by exact_mod_cast hu) (by exact_mod_cast hv), abs_div, abs_mul]
  have h : |(u.a:ℝ)| * |(v.a:ℝ)| ≤ 4*A^2 := by
    nlinarith [mul_le_mul hu' hv' (abs_nonneg _) (by positivity)]
  rw [mul_comm (v.c:ℝ) (u.a:ℝ)] at hi
  exact div_le_div₀ (abs_nonneg _) hi
    (mul_pos (abs_pos.mpr (by exact_mod_cast hu)) (abs_pos.mpr (by exact_mod_cast hv))) h

/-- One free column with a fixed sign for the first coordinate. -/
theorem one_sign_bound (S : Finset Col) {A B K z : ℝ}
    (hA : 0 < A) (hB : A ≤ B) (hK : 0 ≤ K)
    (hbox : ∀ v ∈ S, A ≤ |(v.a:ℝ)| ∧ |(v.a:ℝ)| ≤ 2*A ∧
      |(v.b:ℝ)| ≤ B ∧ |v.ratio-z| ≤ K/A^2)
    (hsign : ∀ u ∈ S, ∀ v ∈ S, (0 ≤ u.a ↔ 0 ≤ v.a)) :
    (S.card : ℝ) ≤ (1+8*K) * (3*B/A) := by
  have hn : ∀ v ∈ S, v.a ≠ 0 := by
    intro v hv
    exact_mod_cast (abs_pos.mp (lt_of_lt_of_le hA (hbox v hv).1))
  apply byImage S ratio (by have : 0 < B := hA.trans_le hB; positivity)
  · have hwidth : 0 ≤ K/A^2 := by positivity
    have hsep := separated (S.image ratio) id (δ := 1/(4*A^2))
      (l := z-K/A^2) (u := z+K/A^2) (by positivity) (by linarith)
      (by
        intro a ha
        obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
        obtain ⟨hl,hr⟩ := abs_le.mp (hbox v hv).2.2.2
        dsimp
        constructor <;> linarith)
      (by
        intro a ha b hb hne
        obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
        exact ratio_gap hA (hn u hu) (hn v hv) (hbox u hu).2.1 (hbox v hv).2.1 hne)
    convert hsep using 1
    field_simp
    ring
  · intro t _
    have hb : 0 < B := hA.trans_le hB
    have hsep := separated (S.filter fun v => v.ratio = t) (fun v => (v.b:ℝ))
      (l := -B) (u := B) hA (by linarith)
      (by
        intro v hv
        exact abs_le.mp (hbox v (mem_filter.mp hv).1).2.2.1)
      (by
        intro u hu v hv hne
        obtain ⟨hu,eu⟩ := mem_filter.mp hu
        obtain ⟨hv,ev⟩ := mem_filter.mp hv
        exact (hbox u hu).1.trans (fibre_gap (hn u hu) (hn v hv)
          (eu.trans ev.symm) (hsign u hu v hv) hne))
    exact hsep.trans (by field_simp; linarith)

/-- Integer spacing costs a constant per ratio and O(B/A) per fibre. -/
theorem free_column_bound (S : Finset Col) {A B K z : ℝ}
    (hA : 0 < A) (hB : A ≤ B) (hK : 0 ≤ K)
    (hbox : ∀ v ∈ S, A ≤ |(v.a:ℝ)| ∧ |(v.a:ℝ)| ≤ 2*A ∧
      |(v.b:ℝ)| ≤ B ∧ |v.ratio-z| ≤ K/A^2) :
    (S.card : ℝ) ≤ (1+8*K) * (6*B/A) := by
  let P : Col → Prop := fun v => 0 ≤ v.a
  have h₁ := one_sign_bound (S.filter P) hA hB hK
    (fun v hv => hbox v (mem_filter.mp hv).1)
    (fun u hu v hv => iff_of_true (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have h₂ := one_sign_bound (S.filter (fun v => ¬ P v)) hA hB hK
    (fun v hv => hbox v (mem_filter.mp hv).1)
    (fun u hu v hv => iff_of_false (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have card : ((S.filter P).card:ℝ) + (S.filter (fun v => ¬ P v)).card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) P
  rw [← card]
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

end Col


/-- Both signs of a signed sum of the three shape logarithms. -/
def pair (x b : ℝ) := max (x-b) 0 + max (-x-b) 0

lemma pair_shift (x b : ℝ) (hb : -(1/4) ≤ b) :
    pair x b ≤ pair x (1/4) + max (1/4-b) 0 := by
  unfold pair
  have h₁ := le_max_left (x-1/4) (0:ℝ)
  have h₂ := le_max_left (-x-1/4) (0:ℝ)
  have h₃ := le_max_left (1/4-b) (0:ℝ)
  have h₄ := le_max_right (x-1/4) (0:ℝ)
  have h₅ := le_max_right (-x-1/4) (0:ℝ)
  have h₆ := le_max_right (1/4-b) (0:ℝ)
  rcases max_choice (x-b) 0 with h | h <;>
    rcases max_choice (-x-b) 0 with k | k <;> linarith

def phi (x y z b : ℝ) :=
  pair (x+y+z) b + pair (x+y-z) b + pair (x-y+z) b + pair (x-y-z) b - 2*x-y-z

/-- Affine majorants at the four vertices, avoiding any appeal to generic
polyhedral optimization. -/
theorem shape (x y z b : ℝ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 1/2) (hb : -(1/4) ≤ b) : phi x y z b ≤ max (1-4*b) 0 := by
  have h₁ : pair (x+y+z) (1/4) ≤ (x/2+y+z) + 0 := by
    exact add_le_add (max_le (by linarith) (by linarith)) (max_le (by linarith) le_rfl)
  have h₂ : pair (x+y-z) (1/4) ≤ (x/2+y-z) + 0 := by
    exact add_le_add (max_le (by linarith) (by linarith)) (max_le (by linarith) le_rfl)
  have h₃ : pair (x-y+z) (1/4) ≤ (x-y+z)/2 + 0 := by
    exact add_le_add (max_le (by linarith) (by linarith)) (max_le (by linarith) le_rfl)
  have h₄ : pair (x-y-z) (1/4) ≤ (x-y)/2 + z/2 := by
    exact add_le_add (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hmm : 4 * max (1/4-b) (0:ℝ) ≤ max (1-4*b) 0 := by
    rcases max_choice (1/4-b) (0:ℝ) with h|h <;>
      linarith [le_max_left (1-4*b) 0, le_max_right (1-4*b) 0]
  unfold phi
  linarith [pair_shift (x+y+z) b hb, pair_shift (x+y-z) b hb, pair_shift (x-y+z) b hb,
    pair_shift (x-y-z) b hb]

theorem shape_of_range (x y z t : ℝ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 1/2) (ht : t ≤ 7/2) :
    phi x y z ((3-t)/2) ≤ max (2*t-5) 0 := by
  have h := shape x y z ((3-t)/2) hz hzy hyx hx (by linarith)
  rwa [show (1:ℝ)-4*((3-t)/2) = 2*t-5 by ring] at h


namespace Col

/-- A choice of one component in a column and the reciprocal diagonal weight. -/
def den (v : Col) (i : Bool) : ℝ := if i then v.a else v.b
def num (v : Col) (i : Bool) : ℝ := if i then v.c else v.d
def wt (s : ℝ) (i : Bool) : ℝ := if i then s else s⁻¹

def tau (v : Col) (i : Bool) : ℝ := v.num i / v.den i

def shift (v : Col) (k : ℤ) : Col where
  a := v.a
  b := v.b
  c := v.c + k * v.a
  d := v.d + k * v.b
  det := by linear_combination v.det

theorem shift_num (v : Col) (i : Bool) (k : ℤ) :
    (v.shift k).num i = v.num i + k * v.den i := by
  cases i <;> simp [num, den, shift]

theorem shift_den (v : Col) (i : Bool) (k : ℤ) : (v.shift k).den i = v.den i := by
  cases i <;> rfl

/-- One entry of the integral slice in the three selected directions. -/
def entry (u v w : Col) (i j k : Bool) : ℝ :=
  u.num i * v.den j * w.den k + u.den i * v.num j * w.den k +
    u.den i * v.den j * w.num k

theorem shift_entry (u v w : Col) (i j k : Bool) (m : ℤ) :
    entry u v (w.shift m) i j k =
      entry u v w i j k + (m:ℝ)*u.den i*v.den j*w.den k := by
  simp only [entry, shift_num, shift_den]
  ring

/-- The dyadic interval and box for y, and a large component of the
weighted vector. Q controls the distortion of the real reduction. -/
structure Box (v : Col) (i : Bool) (A s L Q : ℝ) : Prop where
  s_one : 1 ≤ s
  a_lo : A ≤ |(v.a : ℝ)|
  a_hi : |(v.a : ℝ)| ≤ 2*A
  a_box : |(v.a : ℝ)| *s ≤ L
  b_box : |(v.b : ℝ)| ≤ L*s
  big : L ≤ Q*(|v.den i| * wt s i)

variable {v : Col} {i : Bool} {A s L Q : ℝ}

lemma Box.scale (h : v.Box i A s L Q) : 0 < wt s i := by
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one h.s_one
  cases i <;> simp [wt, hs]

lemma Box.nonzero (h : v.Box i A s L Q) (hl : 0 < L) : v.den i ≠ 0 := by
  intro hz
  have := h.big
  rw [hz, abs_zero, zero_mul, mul_zero] at this
  exact hl.not_ge this

lemma Box.a_le (h : v.Box i A s L Q) : A ≤ L :=
  h.a_lo.trans ((le_mul_of_one_le_right (abs_nonneg _) h.s_one).trans h.a_box)

/-- If the b-coordinate was larger, the determinant makes the two
ratios differ by precisely 1/(a*b). -/
lemma Box.ratio_close (h : v.Box i A s L Q) (hA : 0 < A) (hQ : 0 < Q) :
    |v.ratio - v.tau i| ≤ Q/A^2 := by
  have hl := hA.trans_le h.a_le
  have hd := h.nonzero hl
  cases i with
  | true =>
    simp only [tau, ratio, num, den, ite_true, sub_self, abs_zero]
    positivity
  | false =>
    have ha := abs_pos.mp (hA.trans_le h.a_lo)
    have hb : (v.b:ℝ) ≠ 0 := hd
    have hu : L ≤ Q * |(v.b:ℝ)| := by
      have H := h.big
      simp only [den, wt, Bool.false_eq_true, ite_false] at H
      exact H.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (inv_le_one_of_one_le₀ h.s_one)) hQ.le)
    simp only [tau, ratio, num, den, Bool.false_eq_true, ite_false]
    rw [div_sub_div _ _ ha hb,
      v.det_real, abs_div, abs_one, abs_mul]
    rw [div_le_div_iff₀ (mul_pos (abs_pos.mpr ha) (abs_pos.mpr hb)) (by positivity)]
    have hm := mul_le_mul h.a_lo (h.a_le.trans hu) hA.le (abs_nonneg _)
    nlinarith

theorem short_slice {u v w : Col} {i j k : Bool} {A B D s t r L Q : ℝ}
    (hu : u.Box i A s L Q) (hv : v.Box j B t L Q) (hw : w.Box k D r L Q)
    (hL : 0 < L) (hQ : 0 < Q)
    (he : |entry u v w i j k| * (wt s i * wt t j * wt r k) ≤ L) :
    |u.tau i + v.tau j + w.tau k| ≤ Q^3 / L^2 := by
  have hua := hu.nonzero hL
  have hva := hv.nonzero hL
  have hwa := hw.nonzero hL
  have e : entry u v w i j k =
      (u.tau i + v.tau j + w.tau k)*(u.den i*v.den j*w.den k) := by
    unfold entry tau
    field_simp
  have e₂ : |u.tau i + v.tau j + w.tau k| * L^3 ≤ L*Q^3 := by
    have hmul := mul_le_mul
      (mul_le_mul hu.big hv.big hL.le (hL.le.trans hu.big)) hw.big hL.le
        (mul_nonneg (hL.le.trans hu.big) (hL.le.trans hv.big))
    rw [e, abs_mul, abs_mul, abs_mul] at he
    rw [show L*L*L=L^3 by ring] at hmul
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul
        (abs_nonneg _)
      _ = |u.tau i + v.tau j + w.tau k| * (|u.den i| * |v.den j| * |w.den k|) *
          (wt s i * wt t j * wt r k) * Q^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
  apply le_of_mul_le_mul_left _ hL
  convert e₂ using 1
  ring

end Col


theorem integers (S : Finset ℤ) {M : ℝ} (hM : 1 ≤ M)
    (hbound : ∀ x ∈ S, |(x:ℝ)| ≤ M) : (S.card : ℝ) ≤ 3*M := by
  have h := separated S (fun x => (x:ℝ)) (δ := 1) (l := -M) (u := M) zero_lt_one
    (by linarith) (fun x hx => abs_le.mp (hbound _ hx)) (by
      intro x _ y _ hne
      rw [← Int.cast_sub]
      exact Col.integer_gap (sub_ne_zero.mpr hne))
  linarith

theorem product_count {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z] (S : Finset X) (f : X → Y) (g : X → Z)
    {F G : ℝ} (hF : ((S.image f).card:ℝ) ≤ F)
    (hG : ((S.image g).card:ℝ) ≤ G)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y) :
    (S.card:ℝ) ≤ F * G := by
  have hcard := Finset.card_le_card_of_injOn (s := S)
    (t := S.image f ×ˢ S.image g) (fun x => (f x, g x))
    (fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩)
    (fun x hx y hy he => hinj x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he))
  rw [card_product] at hcard
  exact (show (S.card:ℝ) ≤ ((S.image f).card:ℝ) * (S.image g).card by
    exact_mod_cast hcard).trans (mul_le_mul hF hG (by positivity)
      (le_trans (by positivity) hF))

namespace Col

/-- The canonical lift of the second column, when there is a witness. -/
def canonical (v : Col) : Col :=
  Classical.choose (show ∃ w : Col, w.a = v.a ∧ w.b = v.b from ⟨v,rfl,rfl⟩)

theorem canonical_coords (v : Col) : v.canonical.a = v.a ∧ v.canonical.b = v.b :=
  Classical.choose_spec (show ∃ w : Col, w.a = v.a ∧ w.b = v.b from ⟨v,rfl,rfl⟩)

theorem canonical_eq {u v : Col} (ha : u.a = v.a) (hb : u.b = v.b) :
    u.canonical = v.canonical := by
  unfold canonical
  simp_rw [ha, hb]

lemma canonical_idem (v : Col) : v.canonical.canonical = v.canonical :=
  canonical_eq v.canonical_coords.1 v.canonical_coords.2

/-- Bezout completions differ by an integral shear. -/
lemma completion {u v : Col} (ha : u.a = v.a) (hb : u.b = v.b) :
    ∃ m : ℤ, v = u.shift m := by
  refine ⟨u.c*v.d - u.d*v.c, ?_⟩
  have hd := v.det
  rw [← ha, ← hb] at hd
  have h₁ : v.c = u.c + (u.c*v.d - u.d*v.c)*u.a := by
    linear_combination u.c*hd - v.c*u.det
  have h₂ : v.d = u.d + (u.c*v.d - u.d*v.c)*u.b := by
    linear_combination u.d*hd - v.d*u.det
  have e : ∀ x y : Col, x.a = y.a → x.b = y.b → x.c = y.c → x.d = y.d → x = y := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
    simp; tauto
  exact e _ _ ha.symm hb.symm h₁ h₂

/-- Simultaneous normalization of every integral entry, preserving all
three y-vectors, absorbing the integer summand into the free column. -/
theorem normalize (u v w : Col) (m : ℤ) :
    ∃ w' : Col, w'.a = w.a ∧ w'.b = w.b ∧ ∀ i j k : Bool,
      entry u.canonical v.canonical w' i j k =
        entry u v w i j k + (m:ℝ)*u.den i*v.den j*w.den k := by
  obtain ⟨a,ha⟩ := completion u.canonical_coords.1 u.canonical_coords.2
  obtain ⟨b,hb⟩ := completion v.canonical_coords.1 v.canonical_coords.2
  refine ⟨w.shift (m+a+b), rfl, rfl, ?_⟩
  intro i j k
  conv_rhs => rw [ha,hb]
  simp only [entry, shift_num, shift_den, Int.cast_add]
  ring

theorem fixed_count (S : Finset Col) {A M : ℝ} (hA : 1 ≤ A) (hM : 1 ≤ M)
    (h : ∀ v ∈ S, v.canonical = v ∧ |(v.a:ℝ)| ≤ 2*A ∧ |(v.b:ℝ)| ≤ M) :
    (S.card : ℝ) ≤ 18*A*M := by
  have ha := integers (S.image Col.a) (M := 2*A) (by linarith)
    (by rintro _ hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact (h v hv).2.1)
  have hb := integers (S.image Col.b) hM
    (by rintro _ hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact (h v hv).2.2)
  have hg := product_count S Col.a Col.b ha hb (fun u hu v hv hea heb =>
    (h u hu).1.symm.trans ((canonical_eq hea heb).trans (h v hv).1))
  linarith

theorem free_count (S : Finset Col) (u v : Col) {i j k : Bool} {A B D s t r L Q : ℝ}
    (hu : u.Box i A s L Q) (hv : v.Box j B t L Q)
    (hD : 1 ≤ D) (hL : D ≤ L) (hr : 1 ≤ r) (hQ : 0 < Q)
    (hw : ∀ w ∈ S, w.Box k D r L Q ∧
      |entry u v w i j k| * (wt s i * wt t j * wt r k) ≤ L) :
    (S.card:ℝ) ≤ (1+8*(Q+Q^3)) * (6*(L*r)/D) := by
  have hd := zero_lt_one.trans_le hD
  have hl := hd.trans_le hL
  apply free_column_bound S (z := -(u.tau i+v.tau j)) hd
    (hL.trans (le_mul_of_one_le_right hl.le hr)) (by positivity)
  intro w hw'
  obtain ⟨hbox, he⟩ := hw w hw'
  refine ⟨hbox.a_lo,hbox.a_hi,hbox.b_box,?_⟩
  have hshort := short_slice hu hv hbox hl hQ he
  have hc := hbox.ratio_close hd hQ
  rw [show w.ratio - -(u.tau i+v.tau j) =
    (w.ratio-w.tau k) + (u.tau i+v.tau j+w.tau k) by ring, add_div]
  exact (abs_add_le _ _).trans (add_le_add hc (hshort.trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))))

end Col


/-- One dyadic shape and component choice for the slice. The free column
is placed last. The order of the other two columns is arbitrary. -/
structure Block (A B D s t r L Q : ℝ) : Prop where
  a : 1 ≤ A
  b : 1 ≤ B
  d : 1 ≤ D
  s_one : 1 ≤ s
  t_one : 1 ≤ t
  r_one : 1 ≤ r
  sa : A*s ≤ L
  tb : B*t ≤ L
  rd : D*r ≤ L
  max_a : A ≤ D
  max_b : B ≤ D
  q : 0 < Q

abbrev Triple := Col × Col × Col

structure Slice (A B D s t r L Q : ℝ) (i j k : Bool) (z : Triple) : Prop where
  first : z.1.canonical = z.1
  second : z.2.1.canonical = z.2.1
  hu : z.1.Box i A s L Q
  hv : z.2.1.Box j B t L Q
  hw : z.2.2.Box k D r L Q
  small : |Col.entry z.1 z.2.1 z.2.2 i j k| * (Col.wt s i * Col.wt t j * Col.wt r k) ≤ L

def sliceConstant (Q : ℝ) := 1944*(1 + 8*(Q+Q^3))

lemma Block.loss {A B D s t r L Q : ℝ} (H : Block A B D s t r L Q) :
    A*B*max s (max t r) ≤ L*D := by
  have ha := zero_lt_one.trans_le H.a
  have hb := zero_lt_one.trans_le H.b
  have hd := zero_lt_one.trans_le H.d
  have hr := zero_lt_one.trans_le H.r_one
  have hs := zero_lt_one.trans_le H.s_one
  have ht := zero_lt_one.trans_le H.t_one
  rcases max_choice s (max t r) with h | h
  · rw [h, mul_right_comm]
    exact mul_le_mul H.sa H.max_b hb.le (le_trans (by positivity) H.sa)
  rw [h]
  rcases max_choice t r with e | e
  · rw [e, mul_comm A B, mul_right_comm]
    exact mul_le_mul H.tb H.max_a ha.le (le_trans (by positivity) H.tb)
  rw [e, mul_right_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right H.max_a hr.le).trans H.rd)
    H.max_b hb.le (le_trans (by positivity) H.rd)

/-- Count all admissible integral triples in a block against the two
smaller shape factors. The constant is independent of every dyadic scale. -/
theorem slice_count (S : Finset Triple) {A B D s t r L Q : ℝ} {i j k : Bool}
    (H : Block A B D s t r L Q)
    (hs : ∀ z ∈ S, Slice A B D s t r L Q i j k z) :
    (S.card:ℝ) ≤ sliceConstant Q * L^4 * (s*t*r) / max s (max t r) := by
  have ha := H.a
  have hb := H.b
  have hd := H.d
  have h₁ := H.s_one
  have h₂ := H.t_one
  have h₃ := H.r_one
  have hq := H.q
  have hD := (le_mul_of_one_le_right (zero_le_one.trans hd) h₃).trans H.rd
  have hl := hd.trans hD
  have hls := one_le_mul_of_one_le_of_one_le hl h₁
  have hlt := one_le_mul_of_one_le_of_one_le hl h₂
  let f : Triple → Col × Col := fun z => (z.1, z.2.1)
  have hfirst := Col.fixed_count ((S.image f).image Prod.fst) ha hls (by
    intro _ hx
    obtain ⟨q,hqq,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hqq
    exact ⟨(hs z hz).first,(hs z hz).hu.a_hi,(hs z hz).hu.b_box⟩)
  have hsecond := Col.fixed_count ((S.image f).image Prod.snd) hb hlt (by
    intro _ hx
    obtain ⟨q,hqq,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hqq
    exact ⟨(hs z hz).second,(hs z hz).hv.a_hi,(hs z hz).hv.b_box⟩)
  have himg := product_count (S.image f) Prod.fst Prod.snd hfirst hsecond
    (fun _ _ _ _ he hf => Prod.ext he hf)
  have hfin : (S.card:ℝ) ≤ (18*A*(L*s)*(18*B*(L*t))) *
      ((1+8*(Q+Q^3))*(6*(L*r)/D)) := by
    apply byImage S f (by positivity) himg
    intro pair hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    let V := S.filter fun a => f a = f z
    let g : Triple → Col := fun a => a.2.2
    have hc : V.card ≤ (V.image g).card := by
      apply card_le_card_of_injOn g (fun _ h => mem_image_of_mem g h)
      intro x hx y hy he
      have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact Prod.ext (congrArg (@Prod.fst Col Col) eq) (Prod.ext (congrArg (@Prod.snd Col Col) eq) he)
    apply (show (V.card:ℝ) ≤ (V.image g).card by exact_mod_cast hc).trans
    apply Col.free_count (V.image g) z.1 z.2.1 (k := k) (hs z hz).hu (hs z hz).hv hd hD h₃ hq
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hmem,he⟩ := mem_filter.mp hx
    have hx₁ : x.1 = z.1 := congrArg (@Prod.fst Col Col) he
    have hx₂ : x.2.1 = z.2.1 := congrArg (@Prod.snd Col Col) he
    exact ⟨(hs x hmem).hw, by rw [← hx₁,← hx₂]; exact (hs x hmem).small⟩
  apply hfin.trans
  have hm : 0 < max s (max t r) := by positivity
  have hD₀ := zero_lt_one.trans_le hd
  rw [le_div_iff₀ hm]
  let c := sliceConstant Q * L^3 * (s*t*r)
  have hc : 0 ≤ c := by unfold c sliceConstant; positivity
  calc
    _ = c * (A*B*max s (max t r)) / D := by unfold c sliceConstant; ring
    _ ≤ c * (L*D) / D := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H.loss hc) hD₀.le
    _ = _ := by unfold c; field_simp

end TwoMarked.Distinguished
