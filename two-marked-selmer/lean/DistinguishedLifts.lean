import Distinguished

/-!
# Lifting a short integral slice

An integral tensor is viewed as eight columns with a common primitive
normal. We count lifts before dividing out shear multiplicity.
-/
noncomputable section
namespace TwoMarked.Distinguished
open Finset
open scoped Classical

abbrev Vec := ℤ × ℤ
abbrev Index := Bool × Bool × Bool
abbrev Array4 := Index → Vec

def dot (x y : Vec) := x.1 * y.1 + x.2 * y.2

def primitive (x : Vec) := ∃ w : Vec, dot x w = 1

theorem diff {x z z' : Vec} (hx : primitive x)
    (he : dot x z = dot x z') (hne : z ≠ z') :
    ∃ k : ℤ, k ≠ 0 ∧ z.1-z'.1 = k*x.2 ∧ z.2-z'.2 = -k*x.1 := by
  obtain ⟨w,hw⟩ := hx
  let k := w.2*(z.1-z'.1) - w.1*(z.2-z'.2)
  unfold dot at hw he
  have h₁ : z.1-z'.1 = k*x.2 := by
    unfold k
    linear_combination w.1*he - (z.1-z'.1)*hw
  have h₂ : z.2-z'.2 = -k*x.1 := by
    unfold k
    linear_combination w.2*he - (z.2-z'.2)*hw
  refine ⟨k,?_,h₁,h₂⟩
  intro hz
  rw [hz,zero_mul] at h₁
  rw [hz,neg_zero,zero_mul] at h₂
  exact hne (Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂))

def coeff (i : Bool) (s : ℝ) (x : Vec) : ℝ :=
  if i then (x.1:ℝ)*s else (x.2:ℝ)/s

/-- Retain either coordinate of the primitive difference with enough size. -/
theorem line_count (S : Finset Vec) {x : Vec} {s h B : ℝ} {c : ℤ}
    (hx : primitive x) (hb : 0 ≤ B) (hh : 0 < h)
    (hbig : h ≤ max (|(x.2:ℝ)*s|) (|(x.1:ℝ)/s|))
    (hbox : ∀ z ∈ S, dot x z = c ∧ ∀ i, |coeff i s z| ≤ B) :
    (S.card:ℝ) ≤ 1 + 2*B/h := by
  obtain ⟨i, hi⟩ : ∃ i : Bool, h ≤ |coeff i s (x.2,-x.1)| := by
    rcases le_max_iff.mp hbig with hi | hi
    · exact ⟨true,hi⟩
    · exact ⟨false,by simpa [coeff, neg_div] using hi⟩
  rw [show 2*B = B - -B by ring]
  apply separated S (coeff i s) hh (by linarith) (fun z hz => abs_le.mp ((hbox z hz).2 i))
  intro z hz z' hz' hne
  obtain ⟨k,hk,h₁,h₂⟩ := diff hx ((hbox z hz).1.trans (hbox z' hz').1.symm) hne
  have eq : coeff i s z - coeff i s z' = k * coeff i s (x.2,-x.1) := by
    cases i with
    | true =>
      simp only [coeff, ite_true]
      rw [← sub_mul, ← Int.cast_sub,h₁,Int.cast_mul,mul_assoc]
    | false =>
      simp only [coeff, Bool.false_eq_true, ite_false, Int.cast_neg]
      rw [← sub_div, ← Int.cast_sub,h₂,Int.cast_mul,Int.cast_neg]
      ring
  rw [eq,abs_mul]
  exact hi.trans (le_mul_of_one_le_left (abs_nonneg _) (Col.integer_gap hk))

private theorem mono_prod {I : Type*} (S : Finset I) (f g : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, f i ≤ g i) : ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact mul_le_mul (hg a) ih (prod_nonneg (fun i _ => hf i)) ((hf a).trans (hg a))

theorem grid_count {I Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq Y]
    (S : Finset (I → Y)) (B : I → ℝ)
    (hf : ∀ i, ((S.image fun z => z i).card:ℝ) ≤ B i) :
    (S.card:ℝ) ≤ ∏ i, B i := by
  let U (i : I) := S.image fun z => z i
  have h : S ⊆ Fintype.piFinset U := by
    intro v hv
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ hv)
  have hcard := card_le_card h
  rw [Fintype.card_piFinset] at hcard
  exact (show (S.card:ℝ) ≤ ∏ i, ((U i).card:ℝ) by exact_mod_cast hcard).trans
    (mono_prod _ _ _ (fun _ => by positivity) hf)

/-- Column ranges can vary across all eight sign choices. -/
theorem lift_count (S : Finset Array4) {x : Vec} {s h : ℝ} {c : Index → ℤ} {B : Index → ℝ}
    (hx : primitive x) (hb : ∀ i, 0 ≤ B i) (hh : 0 < h)
    (hbig : h ≤ max (|(x.2:ℝ)*s|) (|(x.1:ℝ)/s|))
    (hbox : ∀ V ∈ S, ∀ i, dot x (V i) = c i ∧ ∀ j, |coeff j s (V i)| ≤ B i) :
    (S.card:ℝ) ≤ ∏ i, (1 + 2*(B i)/h) := by
  apply grid_count
  intro i
  apply line_count _ (c := c i) hx (hb i) hh hbig
  rintro _ hz
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hz
  exact hbox V hV i

theorem count_vectors (S : Finset Vec) {s h : ℝ}
    (hs : 0 < s) (hh : 1 ≤ h*s) (hh' : 1 ≤ h/s)
    (hx : ∀ x ∈ S, |(x.1:ℝ)| ≤ h*s ∧ |(x.2:ℝ)| ≤ h/s) : (S.card:ℝ) ≤ 9*h^2 := by
  have hg := product_count S Prod.fst Prod.snd
    (integers _ hh (by
      intro a ha
      obtain ⟨_,h,rfl⟩ := mem_image.mp ha
      exact (hx _ h).1))
    (integers _ hh' (by
      intro a ha
      obtain ⟨_,h,rfl⟩ := mem_image.mp ha
      exact (hx _ h).2))
    (fun _ _ _ _ => Prod.ext)
  apply hg.trans
  field_simp
  linarith


def pm (i : Bool) (x : ℝ) := if i then x else -x

def expo (i : Index) (x y z : ℝ) := pm i.1 x + pm i.2.1 y + pm i.2.2 z

theorem expo_sum (x y z b : ℝ) :
    ∑ i : Index, max (b + expo i x y z) 0 = 8*b + (phi x y z b + 2*x+y+z) := by
  have hh : ∀ a : ℝ, max a 0 = a + max (-a) 0 := by
    intro a
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  simp only [Index,Fintype.sum_prod_type,Fintype.sum_bool,expo,pm,ite_true,
    Bool.false_eq_true,ite_false]
  conv_lhs => enter [1,1,1]; rw [hh]
  conv_lhs => enter [1,1,2]; rw [hh]
  conv_lhs => enter [1,2,1]; rw [hh]
  conv_lhs => enter [1,2,2]; rw [hh]
  conv_lhs => enter [2,1,1]; rw [hh]
  conv_lhs => enter [2,1,2]; rw [hh]
  conv_lhs => enter [2,2,1]; rw [hh]
  conv_lhs => enter [2,2,2]; rw [hh]
  unfold phi pair
  ring_nf

lemma power_one_plus {H K u v : ℝ} (hh : 1 ≤ H) (hk : 0 ≤ K)
    (hu : u ≤ K*H^v) : 1+u ≤ (1+K)*H^(max v 0) := by
  have hm : 1 ≤ H^(max v 0) := Real.one_le_rpow hh (le_max_right _ _)
  have hv := Real.rpow_le_rpow_of_exponent_le hh (le_max_left v 0)
  rw [add_mul,one_mul]
  exact add_le_add hm (hu.trans (mul_le_mul_of_nonneg_left hv hk))

set_option maxHeartbeats 800000 in
/-- Eight actual lift factors, including all ranges below one, converted
to the sharp shape penalty. -/
theorem shape_product (B : Index → ℝ) {x y z t H K h : ℝ}
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hx : x ≤ 1/2) (ht : t ≤ 7/2) (hh : 1 ≤ H) (hk : 0 ≤ K) (hh' : 0 < h)
    (hb : ∀ i, 0 ≤ B i)
    (hB : ∀ i, 2*B i/h ≤ K * H^((3-t)/2 + expo i x y z)) :
    ∏ i, (1 + 2*(B i)/h) ≤
      (1+K)^8 * H^(8*((3-t)/2) + (max (2*t-5) 0 + 2*x+y+z)) := by
  let b := (3-t)/2
  have hp := zero_lt_one.trans_le hh
  have h := mono_prod univ (fun i => 1 + 2*B i/h)
    (fun i => (1+K)* H^(max (b + expo i x y z) 0))
    (fun i => by have := hb i; positivity) (fun i => power_one_plus hh hk (hB i))
  apply h.trans
  rw [prod_mul_distrib, prod_const, card_univ, show Fintype.card Index = 8 by decide,
    ← Real.rpow_sum_of_pos hp, expo_sum]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hh (by
      dsimp [b]; linarith [shape_of_range x y z t hz hzy hyx hx ht])) (by positivity)


/-- The product order of the three dyadic denominators can differ from
the order of the three shape parameters. -/
def raw (x y z b : ℝ) :=
  ∑ i : Index, max (b + expo i x y z) 0 - (x+y+z) - max x (max y z)

lemma raw_swap (x y z b : ℝ) : raw x y z b = raw y x z b := by
  unfold raw
  rw [max_left_comm]
  simp only [Index,Fintype.sum_prod_type,Fintype.sum_bool,expo,pm,ite_true,
    Bool.false_eq_true,ite_false]
  ring_nf

lemma raw_swap' (x y z b : ℝ) : raw x y z b = raw x z y b := by
  unfold raw
  rw [max_comm y z]
  simp only [Index,Fintype.sum_prod_type,Fintype.sum_bool,expo,pm,ite_true,
    Bool.false_eq_true,ite_false]
  ring_nf

lemma raw_ordered {x y z b : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyx : y ≤ x) (hx : x ≤ 1/2) (hb : -(1/4) ≤ b) :
    raw x y z b ≤ 8*b + max (1-4*b) 0 := by
  unfold raw
  rw [expo_sum, max_eq_left hzy, max_eq_left hyx]
  linarith [shape x y z b hz hzy hyx hx hb]

theorem raw_bound {x y z b : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hz : z ∈ Set.Icc (0:ℝ) (1/2)) (hb : -(1/4) ≤ b) :
    raw x y z b ≤ 8*b + max (1-4*b) 0 := by
  rcases le_total y x with h|h
  · rcases le_total z y with g|g
    · exact raw_ordered hz.1 g h hx.2 hb
    rw [raw_swap']
    rcases le_total z x with i|i
    · exact raw_ordered hy.1 g i hx.2 hb
    rw [raw_swap]
    exact raw_ordered hy.1 h i hz.2 hb
  rw [raw_swap]
  rcases le_total z x with g|g
  · exact raw_ordered hz.1 g h hy.2 hb
  rw [raw_swap']
  rcases le_total z y with i|i
  · exact raw_ordered hx.1 g i hy.2 hb
  rw [raw_swap]
  exact raw_ordered hx.1 h i hz.2 hb

def liftExponent (x y z t : ℝ) :=
  8*((3-t)/2) + max (2*t-5) 0 + (x+y+z) + max x (max y z)

theorem unsorted_product (B : Index → ℝ) {x y z t H K h : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hz : z ∈ Set.Icc (0:ℝ) (1/2))
    (ht : t ≤ 7/2) (hh : 1 ≤ H) (hk : 0 ≤ K) (hh' : 0 < h)
    (hb : ∀ i, 0 ≤ B i)
    (hB : ∀ i, 2*B i/h ≤ K * H^((3-t)/2 + expo i x y z)) :
    ∏ i, (1 + 2*(B i)/h) ≤ (1+K)^8 * H^(liftExponent x y z t) := by
  have hp := zero_lt_one.trans_le hh
  have h := mono_prod univ (fun i => 1 + 2*B i/h)
    (fun i => (1+K)* H^(max ((3-t)/2 + expo i x y z) 0))
    (fun i => by have := hb i; positivity) (fun i => power_one_plus hh hk (hB i))
  apply h.trans
  rw [prod_mul_distrib, prod_const, card_univ, show Fintype.card Index = 8 by decide,
    ← Real.rpow_sum_of_pos hp]
  have hbnd := raw_bound (b := (3-t)/2) hx hy hz (by linarith)
  rw [show 1-4*((3-t)/2) = 2*t-5 by ring] at hbnd
  unfold raw at hbnd
  unfold liftExponent
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)

abbrev Record := Vec × Triple × Array4

def scalarEntry (z : Triple) (i : Index) : ℝ :=
  z.1.entry z.2.1 z.2.2 i.1 i.2.1 i.2.2

/-- Conditions on the reduced representative. No cardinality, analytic or
orbit-counting assumptions. -/
structure Admitted (A B D s t r L Q s₀ h g : ℝ) (i j k : Bool) (W : Index → ℝ)
    (z : Record) : Prop where
  normal : primitive z.1
  horizontal : |(z.1.1:ℝ)| ≤ g*s₀
  vertical : |(z.1.2:ℝ)| ≤ g/s₀
  big : h ≤ max (|(z.1.2:ℝ)*s₀|) (|(z.1.1:ℝ)/s₀|)
  slice : Slice A B D s t r L Q i j k z.2.1
  lift : ∀ e, (dot z.1 (z.2.2 e):ℝ) = scalarEntry z.2.1 e
  box : ∀ e l, |coeff l s₀ (z.2.2 e)| ≤ W e

/-- Finite tensor count in one dyadic block. -/
theorem record_count (S : Finset Record) {A B D s t r L Q s₀ h g : ℝ} {i j k : Bool}
    {W : Index → ℝ} (H : Block A B D s t r L Q)
    (hs : 0 < s₀) (hh : 0 < h) (hh₁ : 1 ≤ g*s₀) (hh₂ : 1 ≤ g/s₀)
    (hw : ∀ e, 0 ≤ W e)
    (hz : ∀ z ∈ S, Admitted A B D s t r L Q s₀ h g i j k W z) :
    (S.card:ℝ) ≤ (9*g^2 * (sliceConstant Q * L^4 * (s*t*r) / max s (max t r))) *
      ∏ e, (1+2*(W e)/h) := by
  let f : Record → Vec × Triple := fun z => (z.1,z.2.1)
  have hv := count_vectors ((S.image f).image Prod.fst) hs hh₁ hh₂ (by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hq
    exact ⟨(hz z hz').horizontal, (hz z hz').vertical⟩)
  have hc := slice_count ((S.image f).image Prod.snd) (i := i) (j := j) (k := k) H (by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hq
    exact (hz z hz').slice)
  have himg := product_count _ Prod.fst Prod.snd hv hc (fun _ _ _ _ => Prod.ext)
  apply byImage S f (prod_nonneg (fun e _ => by have := hw e; positivity)) himg
  intro q hq
  obtain ⟨z,hzs,rfl⟩ := mem_image.mp hq
  let U := S.filter fun a => f a = f z
  let π : Record → Array4 := fun a => a.2.2
  have hcard : U.card ≤ (U.image π).card := by
    apply card_le_card_of_injOn π (fun _ h => mem_image_of_mem π h)
    intro x hx y hy he
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact Prod.ext (congrArg (@Prod.fst Vec Triple) eq)
      (Prod.ext (congrArg (@Prod.snd Vec Triple) eq) he)
  apply (show (U.card:ℝ) ≤ (U.image π).card by exact_mod_cast hcard).trans
  apply lift_count _ (c := fun e => dot z.1 (z.2.2 e)) (hz z hzs).normal hw hh (hz z hzs).big
  intro v hv e
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hqs,he⟩ := mem_filter.mp hq
  refine ⟨?_,(hz q hqs).box e⟩
  have he₁ : q.1 = z.1 := congrArg (@Prod.fst Vec Triple) he
  have he₂ : q.2.1 = z.2.1 := congrArg (@Prod.snd Vec Triple) he
  have eq := (hz q hqs).lift e
  rw [he₁,he₂, ← (hz z hzs).lift e] at eq
  exact_mod_cast eq

end TwoMarked.Distinguished
