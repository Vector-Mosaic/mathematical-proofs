import DistinguishedScale
import DistinguishedCode

open Matrix Finset
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 900000

def top (h₀ : ℝ) := 288*h₀
def base (h₀ : ℝ) := h₀/288
def wide (R h₀ : ℝ) := 2 * top h₀ * (C*R)
def loss := 2*288^2*C
def width (R s t r : ℝ) (e : Index) := C*R / factor s t r e

variable {s t r c h₀ R ρ : ℝ}

lemma C_pos : 0 < C := zero_lt_one.trans_le C_one
lemma loss_pos : 0 < loss := by have := C_pos; unfold loss; positivity
lemma top_pos (hh : 288 < h₀) : 0 < top h₀ := by unfold top; linarith
lemma base_pos (hh : 288 < h₀) : 0 < base h₀ := by unfold base; linarith
lemma wide_pos (hh : 288 < h₀) (hr : 1 ≤ R) : 0 < wide R h₀ := by
  have := C_pos
  have := top_pos hh
  unfold wide
  positivity

lemma factor_pos (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (e : Index) :
    0 < factor s t r e := by
  have hw {a : ℝ} (ha : 0 < a) (i : Bool) : 0 < Col.wt a i := by
    cases i <;> simp [Col.wt,ha]
  exact mul_pos (mul_pos (hw hs _) (hw ht _)) (hw hr _)

lemma width_pos (hR : 0 < R) (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (e : Index) :
    0 < width R s t r e := div_pos (mul_pos C_pos hR) (factor_pos hs ht hr _)

structure Zone (ρ R h₀ : ℝ) : Prop where
  r_one : 1 ≤ R
  big : 288 < h₀
  rho_pos : 0 < ρ
  lo : h₀ ≤ ρ/R^2
  hi : ρ/R^2 ≤ 2*h₀

lemma Zone.side (Z : Zone ρ R h₀) :
    h₀*R ≤ ρ/R ∧ ρ/R ≤ 2*(h₀*R) := by
  have hr := zero_lt_one.trans_le Z.r_one
  have h : ρ/R = ρ/R^2 * R := by field_simp
  rw [h,← mul_assoc 2]
  exact ⟨mul_le_mul_of_nonneg_right Z.lo hr.le,mul_le_mul_of_nonneg_right Z.hi hr.le⟩

lemma Zone.normal {x : Col} {u : ℤ} (Z : Zone ρ R h₀) (hc : 1 ≤ c)
    (hx : Reduced (change ρ (R^2) u) x c 144) :
    1 < breadth x c ∧ base h₀ ≤ breadth x c ∧ breadth x c ≤ top h₀ := by
  have hr := zero_lt_one.trans_le Z.r_one
  obtain ⟨h₁,h₂⟩ := hx.breadth_bounds Z.rho_pos (sq_pos_of_pos hr)
    (zero_lt_one.trans_le hc) (by norm_num)
  unfold base top
  refine ⟨?_,?_,?_⟩ <;> linarith [Z.big,Z.lo,Z.hi]

lemma Zone.side_bound {x : Col} {u : ℤ} (Z : Zone ρ R h₀) (hs : 1 ≤ s)
    (hx : Reduced (change ρ R u) x s 144) :
    1 < breadth x s ∧ breadth x s ≤ wide R h₀ ∧ wide R h₀ ≤ loss * breadth x s := by
  have hr := zero_lt_one.trans_le Z.r_one
  have hh : 0 < h₀ := by linarith [Z.big]
  obtain ⟨h₁,h₂⟩ := hx.breadth_bounds Z.rho_pos hr (zero_lt_one.trans_le hs) (by norm_num)
  have hb : h₀*R ≤ 288*breadth x s := by linarith [Z.side.1]
  refine ⟨by linarith [le_mul_of_one_le_right hh.le Z.r_one,Z.big],?_,?_⟩
  · unfold wide top
    linarith [Z.side.2, mul_le_mul_of_nonneg_right C_one (mul_pos hh hr).le]
  · unfold wide top loss
    linarith [mul_le_mul_of_nonneg_left hb C_pos.le]

lemma Zone.box {x y : Col} {A : ℝ} {u : ℤ} (Z : Zone ρ R h₀) (hs : 1 ≤ s)
    (hx : Reduced (change ρ R u) x s 144)
    (h₁ : A ≤ |(x.a:ℝ)|) (h₂ : |(x.a:ℝ)| ≤ 2*A) (ha : y.a = x.a) (hb : y.b = x.b) :
    ∃ i : Bool, y.Box i A s (wide R h₀) loss := by
  have hsp := zero_lt_one.trans_le hs
  obtain ⟨_,hB,hL⟩ := Z.side_bound hs hx
  obtain ⟨i,hi⟩ : ∃ i, breadth x s = |y.den i| * Col.wt s i := by
    rcases max_choice (|(x.a:ℝ)| *s) (|(x.b:ℝ)|/s) with e|e
    · exact ⟨true,by simp [breadth,Col.den,Col.wt,e,ha]⟩
    · exact ⟨false,by rw [breadth,e]; simp [Col.den,Col.wt,hb,div_eq_mul_inv]⟩
  refine ⟨i,hs,ha.symm ▸ h₁,ha.symm ▸ h₂,?_,?_,hi ▸ hL⟩
  · rw [ha]
    exact (le_max_left _ _).trans hB
  · rw [hb]
    exact (div_le_iff₀ hsp).mp ((le_max_right _ _).trans hB)

lemma dot_weight {x : Col} (hc : 0 < c) (hx : breadth x c ≤ top h₀)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (e : Index) (q : Vec)
    (hq : ∀ l, |coeff l c q| ≤ width R s t r e) :
    |(dot x.normal q:ℝ)| * factor s t r e ≤ wide R h₀ := by
  have h₁ := (le_max_right _ _).trans hx
  have h₂ := (le_max_left _ _).trans hx
  have eq : (dot x.normal q:ℝ) =
      (x.b:ℝ)/c * coeff true c q + (-(x.a:ℝ)*c) * coeff false c q := by
    simp [dot,Col.normal,coeff]
    field_simp
  have hf := factor_pos hs ht hr e
  have hh : 0 ≤ top h₀ := (mul_nonneg (abs_nonneg _) hc.le).trans h₂
  have hq' (i) := (le_div_iff₀ hf).mp (hq i)
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hf.le).trans
  rw [add_mul,abs_mul,abs_mul,abs_div,abs_mul,abs_neg,abs_of_pos hc]
  unfold wide
  rw [two_mul,add_mul]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul h₁ (hq' _) (by positivity) hh
  · rw [mul_assoc]
    exact mul_le_mul h₂ (hq' _) (by positivity) hh

variable {p : ℕ} {a b u v w : ℤ} {x y z d : Col} {A B D : ℝ}

theorem Chart.boxed (τ : Chart p a b u v w) (hh : Height a b u v w R)
    (Z : Zone ρ R h₀) (hp : ρ^2=p)
    (hc : 1 ≤ c) (hs : 1 ≤ s) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hx : Reduced (change ρ (R^2) τ.u) x c 144)
    (hy : Reduced (change ρ R τ.v) y s 144)
    (hz : Reduced (change ρ R τ.w) z t 144)
    (hd : Reduced (change ρ R τ.j) d r 144)
    (hA : A ≤ |(y.a:ℝ)| ∧ |(y.a:ℝ)| ≤ 2*A)
    (hB : B ≤ |(z.a:ℝ)| ∧ |(z.a:ℝ)| ≤ 2*B)
    (hD : D ≤ |(d.a:ℝ)| ∧ |(d.a:ℝ)| ≤ 2*D) :
    ∃ (e : Index) (q : Record),
      Admitted A B D s t r (wide R h₀) loss c (base h₀) (top h₀) e.1 e.2.1 e.2.2
        (width R s t r) q ∧
      q.2.2 = readArray (pushed x y z d τ.tensor) ∧
      q.1.1 = x.b ∧ q.2.1.1.b = y.b ∧ q.2.1.2.1.b = z.b ∧ q.2.1.2.2.b = d.b := by
  have hp₀ := zero_lt_one.trans_le hc
  have hp₁ := zero_lt_one.trans_le hs
  have hp₂ := zero_lt_one.trans_le ht
  have hp₃ := zero_lt_one.trans_le hr
  have hb : ∀ e l, |coeff l c (readArray (pushed x y z d τ.tensor) e)| ≤ width R s t r e := by
    intro e l
    apply (le_div_iff₀ (factor_pos hp₁ hp₂ hp₃ e)).mpr
    rw [← abs_of_pos (factor_pos hp₁ hp₂ hp₃ e), ← abs_mul, weighted,
      cast_pushed,τ.initial hh Z.rho_pos hp,act_mul,act_mul]
    exact hh.initial.reduced hx hy hz hd _ _
  obtain ⟨d',ha',hb',he⟩ := Col.normalize y z d τ.m
  obtain ⟨i,hi⟩ := Z.box hs hy hA.1 hA.2 y.canonical_coords.1 y.canonical_coords.2
  obtain ⟨j,hj⟩ := Z.box ht hz hB.1 hB.2 z.canonical_coords.1 z.canonical_coords.2
  obtain ⟨k,hk⟩ := Z.box hr hd hD.1 hD.2 ha' hb'
  obtain ⟨_,hl,hu⟩ := Z.normal hc hx
  let V := readArray (pushed x y z d τ.tensor)
  have ee (e : Index) : (dot x.normal (V e):ℝ) =
      Col.entry y.canonical z.canonical d' e.1 e.2.1 e.2.2 :=
    (τ.contract _ _ _ _ _).trans (he _ _ _).symm
  refine ⟨(i,j,k),(x.normal,(y.canonical,z.canonical,d'),V),?_,rfl,rfl,
    y.canonical_coords.2,z.canonical_coords.2,hb'⟩
  refine ⟨x.primitive_normal,(div_le_iff₀ hp₀).mp ((le_max_right _ _).trans hu),
    ?_,?_,⟨y.canonical_idem,z.canonical_idem,hi,hj,hk,?_⟩,ee,hb⟩
  · simp only [Col.normal,Int.cast_neg,abs_neg]
    exact (le_div_iff₀ hp₀).mpr ((le_max_left _ _).trans hu)
  · simpa only [Col.normal,Int.cast_neg,abs_mul,abs_neg,abs_div,abs_of_pos hp₀]
      using (show base h₀ ≤ max (|(x.a:ℝ)| * c) (|(x.b:ℝ)| / c) from hl)
  · have := dot_weight hp₀ hu hp₁ hp₂ hp₃ (i,j,k) _ (hb _)
    rw [show (dot x.normal (readArray (pushed x y z d τ.tensor) (i,j,k)):ℝ) = _ from ee (i,j,k)] at this
    exact this

end TwoMarked.Distinguished
