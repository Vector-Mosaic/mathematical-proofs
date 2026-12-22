import TransferencePencilArithmetic

/-! # Fibres of the map from a repeated-root pencil to its rank-one member -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

def shift (a b : ℤ) (x y : Pair) : Block :=
  b • (x.1-y.1) - a • (x.2-y.2)

theorem progressions {c : Coeff} {a b : ℤ} (ha : a*c.1 + b*c.2 = 1)
    {x y : Pair} (h : comb c x = comb c y) :
    c.2 • shift a b x y = x.1-y.1 ∧ -c.1 • shift a b x y = x.2-y.2 := by
  have he (i j) : c.1*x.1 i j+c.2*x.2 i j = c.1*y.1 i j+c.2*y.2 i j := by
    simpa [comb] using congrFun (congrFun h i) j
  constructor <;> funext i j <;>
    simp only [shift,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  · linear_combination (x.1 i j-y.1 i j)*ha - a*he i j
  · linear_combination (x.2 i j-y.2 i j)*ha - b*he i j

variable {r : ℝ} {u v w R : Block} {x y : Pair} {c : Coeff} {a b : ℤ}

private theorem scaled_bound {z : ℤ} (hu : Bounded r u) (hv : Bounded r v)
    (h : z • w = u-v) (i j : Fin 2) : |(w i j:ℝ)| * |(z:ℝ)| ≤ 2*r := by
  have hh : z * w i j = u i j-v i j := by simpa using congrFun (congrFun h i) j
  rw [mul_comm,← abs_mul,← Int.cast_mul,hh,Int.cast_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu i j) (hv i j))

theorem shift_bound (h : 1 ≤ height c) (ha : a*c.1 + b*c.2 = 1)
    (h₀ : comb c x = comb c y)
    (hx : Bounded r x.1 ∧ Bounded r x.2) (hy : Bounded r y.1 ∧ Bounded r y.2) :
    Bounded (2*r / height c) (shift a b x y) := by
  obtain ⟨h₁,h₂⟩ := progressions ha h₀
  have hh : 0 < (height c:ℝ) := by exact_mod_cast (show 0 < height c from h)
  intro i j
  apply (le_div_iff₀ hh).mpr
  rw [height_eq]
  rcases le_total |(c.1:ℝ)| |(c.2:ℝ)| with hc|hc
  · rw [max_eq_right hc]
    exact scaled_bound hx.1 hy.1 h₁ i j
  · rw [max_eq_left hc]
    simpa only [Int.cast_neg,abs_neg] using scaled_bound hx.2 hy.2 h₂ i j

theorem shift_inner (hx : inner R x.1 = 0 ∧ inner R x.2 = 0)
    (hy : inner R y.1 = 0 ∧ inner R y.2 = 0) :
    inner R (shift a b x y) = 0 := by
  have h : inner R (shift a b x y) =
     b*(inner R x.1-inner R y.1) - a*(inner R x.2-inner R y.2) := by
    simp only [inner,shift, Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h,hx.1,hx.2,hy.1,hy.2]
  ring

theorem shift_inj (ha : a*c.1 + b*c.2 = 1)
    {z : Pair} (hx : comb c x = comb c z) (hy : comb c y = comb c z)
    (h : shift a b x z = shift a b y z) : x = y := by
  obtain ⟨h₁,h₂⟩ := progressions ha hx
  obtain ⟨h₃,h₄⟩ := progressions ha hy
  rw [h,h₃] at h₁
  rw [h,h₄] at h₂
  exact Prod.ext (sub_left_inj.mp h₁.symm) (sub_left_inj.mp h₂.symm)

private theorem ext {u v : Block} (h₀ : u 0 0 = v 0 0) (h₁ : u 0 1 = v 0 1)
    (h₂ : u 1 0 = v 1 0) (h₃ : u 1 1 = v 1 1) : u = v := by
  funext i j
  fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃

theorem plane (S : Finset Block) (hR : R ≠ 0) (hr : 1 ≤ r)
    (hs : ∀ u ∈ S, Bounded r u ∧ inner R u = 0) : (S.card : ℝ) ≤ (3*r)^3 := by
  have hcount (i j k l m n : Fin 2)
      (h : ∀ u v, inner R u = 0 → inner R v = 0 →
        u i j = v i j → u k l = v k l → u m n = v m n → u = v) :
      (S.card : ℝ) ≤ (3*r)^3 := by
    let f (u : Block) := (u i j,u k l,u m n)
    let T := segment r ×ˢ segment r ×ˢ segment r
    have hm : Set.MapsTo f S T := by
      intro u hu
      have hb := (hs u hu).1
      exact mem_product.mpr ⟨mem_segment.mpr (hb _ _),mem_product.mpr
        ⟨mem_segment.mpr (hb _ _), mem_segment.mpr (hb _ _)⟩⟩
    have hi : Set.InjOn f S := by
      intro u hu v hv hh
      simp only [f,Prod.mk.injEq] at hh
      exact h u v (hs u hu).2 (hs v hv).2 hh.1 hh.2.1 hh.2.2
    apply (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card_of_injOn f hm hi)).trans
    simp only [T,card_product,Nat.cast_mul]
    rw [← mul_assoc, ← sq, ← pow_succ]
    exact pow_le_pow_left₀ (by positivity) (segment_size hr) _
  by_cases a : R 0 0 ≠ 0
  · refine hcount 0 0 0 1 1 0 ?_
    intro u v hu hv h₀ h₁ h₂
    apply ext h₀ h₁ h₂
    apply mul_left_cancel₀ a
    unfold inner at hu hv
    rw [h₀,h₁,h₂] at hu
    linear_combination hu - hv
  by_cases b : R 0 1 ≠ 0
  · refine hcount 0 0 0 1 1 1 ?_
    intro u v hu hv h₀ h₁ h₃
    refine ext h₀ h₁ ?_ h₃
    apply mul_left_cancel₀ b
    unfold inner at hu hv
    rw [h₀,h₁,h₃] at hu
    linear_combination hv - hu
  by_cases c : R 1 0 ≠ 0
  · refine hcount 0 0 1 0 1 1 ?_
    intro u v hu hv h₀ h₂ h₃
    refine ext h₀ ?_ h₂ h₃
    apply mul_left_cancel₀ c
    unfold inner at hu hv
    rw [h₀,h₂,h₃] at hu
    linear_combination hv - hu
  have d : R 1 1 ≠ 0 := fun hd => hR (ext (not_not.mp a) (not_not.mp b) (not_not.mp c) hd)
  refine hcount 0 1 1 0 1 1 ?_
  intro u v hu hv h₁ h₂ h₃
  refine ext ?_ h₁ h₂ h₃
  apply mul_left_cancel₀ d
  unfold inner at hu hv
  rw [h₁,h₂,h₃] at hu
  linear_combination hu - hv

theorem fibre (S : Finset Pair) (hh : 1 ≤ height c) (hhh : (height c:ℝ) ≤ 2*r)
    (hs : ∀ x ∈ S, Bounded r x.1 ∧ Bounded r x.2)
    (hc : ∀ x ∈ S, Root c x) (hR : ∀ x ∈ S, comb c x = R) :
    (S.card : ℝ) ≤ (3*(2*r / height c))^3 := by
  have hp : 0 < (height c:ℝ) := by exact_mod_cast (show 0 < height c from hh)
  have hr : 1 ≤ 2*r / height c := (one_le_div hp).mpr hhh
  rcases S.eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,card_empty,Nat.cast_zero]
    exact pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hr)) _
  obtain ⟨⟨a,b,ha⟩,hn,_,h₁,h₂⟩ := hc _ hy
  let f (x : Pair) := shift a b x y
  have he (x) (hx : x ∈ S) := (hR x hx).trans (hR _ hy).symm
  have hi : Set.InjOn f S :=
    fun x hx z hz h => shift_inj ha (he x hx) (he z hz) h
  rw [← card_image_of_injOn hi]
  apply plane _ hn hr
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  refine ⟨shift_bound hh ha (he _ hx) (hs _ hx) (hs _ hy),?_⟩
  unfold f
  apply shift_inner _ ⟨h₁,h₂⟩
  rw [← he _ hx]
  exact (hc _ hx).2.2.2

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.fibre
