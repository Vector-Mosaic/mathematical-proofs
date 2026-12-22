import Distinguished

/-!
# Reduction of a real unimodular plane lattice

A bounded rectangle contains a shortest nonzero integral row. A Bezout
complement, followed by a nearest-integer shear, gives a dyadic shape
with uniformly bounded weighted coefficients.
-/

noncomputable section
namespace TwoMarked.Distinguished
open Finset
open scoped Classical

abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

def row (g : Plane) (a b : ℤ) (i : Fin 2) : ℝ := a*g 0 i + b*g 1 i
def len (g : Plane) (a b : ℤ) : ℝ := row g a b 0 ^ 2 + row g a b 1 ^ 2

lemma len_nn (g : Plane) (a b : ℤ) : 0 ≤ len g a b := by unfold len; positivity

lemma inverse_rows {g : Plane} (hg : g.det = 1) (a b : ℤ) :
    (a:ℝ) = row g a b 0 * g 1 1 - row g a b 1 * g 1 0 ∧
    (b:ℝ) = row g a b 1 * g 0 0 - row g a b 0 * g 0 1 := by
  rw [Matrix.det_fin_two] at hg
  unfold row
  constructor
  · linear_combination -(a:ℝ) * hg
  · linear_combination -(b:ℝ) * hg

lemma len_pos {g : Plane} (hg : g.det = 1) {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < len g a b := by
  have ⟨ha,hb⟩ := inverse_rows hg a b
  unfold len
  by_contra! hc
  have hu : row g a b 0 = 0 := by nlinarith [sq_nonneg (row g a b 1)]
  have hv : row g a b 1 = 0 := by nlinarith [sq_nonneg (row g a b 0)]
  rw [hu,hv] at ha hb
  simp at ha hb
  exact h.elim (· ha) (· hb)

lemma interval {n : ℤ} {M : ℝ} (hn : |(n:ℝ)| ≤ M) :
    n ∈ Icc (-⌈M⌉) ⌈M⌉ := by
  have h : |n| ≤ ⌈M⌉ := by exact_mod_cast hn.trans (Int.le_ceil M)
  exact mem_Icc.mpr (abs_le.mp h)

lemma bounded {g : Plane} (hg : g.det = 1) {a b : ℤ} {R : ℝ}
    (h : len g a b ≤ R) :
    |(a:ℝ)| ≤ (R+1)*(|g 1 1|+|g 1 0|) ∧ |(b:ℝ)| ≤ (R+1)*(|g 0 0|+|g 0 1|) := by
  obtain ⟨ha,hb⟩ := inverse_rows hg a b
  have hR := (len_nn g a b).trans h
  unfold len at h
  have hu : |row g a b 0| ≤ R+1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (row g a b 1)])
    (by linarith)
  have hv : |row g a b 1| ≤ R+1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (row g a b 0)])
    (by linarith)
  rw [ha,hb]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,mul_add]
    gcongr
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,mul_add]
    gcongr

theorem shortest {g : Plane} (hg : g.det = 1) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ c d : ℤ, c ≠ 0 ∨ d ≠ 0 → len g a b ≤ len g c d := by
  let R := len g 1 0
  let n : ℤ := ⌈(R+1)*(|g 1 1|+|g 1 0|)⌉
  let m : ℤ := ⌈(R+1)*(|g 0 0|+|g 0 1|)⌉
  let S := (Icc (-n) n ×ˢ Icc (-m) m).filter (fun x => x.1 ≠ 0 ∨ x.2 ≠ 0)
  have hmem : ∀ a b, (a ≠ 0 ∨ b ≠ 0) → len g a b ≤ R → (a,b) ∈ S := by
    intro a b hn hh
    obtain ⟨ha,hb⟩ := bounded hg hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨interval ha,interval hb⟩,hn⟩
  have h₀ := hmem 1 0 (Or.inl one_ne_zero) le_rfl
  obtain ⟨⟨a,b⟩,hab,hle⟩ := S.exists_min_image (fun x => len g x.1 x.2) ⟨_,h₀⟩
  refine ⟨a,b,(mem_filter.mp hab).2,?_⟩
  intro c d hn
  rcases le_total (len g c d) R with h|h
  · exact hle (c,d) (hmem c d hn h)
  · exact (hle (1,0) h₀).trans h

lemma shortest_bezout {g : Plane} (hg : g.det = 1) {a b : ℤ} (hn : a ≠ 0 ∨ b ≠ 0)
    (hle : ∀ c d : ℤ, c ≠ 0 ∨ d ≠ 0 → len g a b ≤ len g c d) :
    ∃ c d : ℤ, a*d - b*c = 1 := by
  let m := a.gcd b
  have hm : 0 < m := hn.elim (Int.gcd_pos_of_ne_zero_left b) (Int.gcd_pos_of_ne_zero_right a)
  obtain ⟨e,he⟩ := Int.gcd_dvd_left a b
  obtain ⟨f,hf⟩ := Int.gcd_dvd_right a b
  change a = (m:ℤ)*e at he
  change b = (m:ℤ)*f at hf
  have hne : e ≠ 0 ∨ f ≠ 0 := by
    by_contra! h
    rw [h.1,mul_zero] at he
    rw [h.2,mul_zero] at hf
    exact hn.elim (· he) (· hf)
  have eq : len g a b = m^2 * len g e f := by
    conv_lhs => rw [he,hf]
    simp only [len,row,Int.cast_mul, Int.cast_natCast]
    ring
  have h₁ : m = 1 := by
    have h := hle e f hne
    rw [eq] at h
    have hh : (m:ℝ)^2 ≤ 1 := le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm)
      (len_pos hg hne)
    have hr : (m:ℝ) ≤ 1 := by nlinarith
    have he' : m ≤ 1 := by exact_mod_cast hr
    omega
  refine ⟨-a.gcdB b,a.gcdA b,?_⟩
  have h := Int.gcd_eq_gcd_ab a b
  change (m:ℤ) = _ at h
  rw [h₁] at h
  simpa [sub_eq_add_neg] using h.symm


def mu (g : Plane) (a b c d : ℤ) : ℝ :=
  row g a b 0 * row g c d 0 + row g a b 1 * row g c d 1

lemma adjust {g : Plane} {a b c d : ℤ} (hp : 0 < len g a b) (he : a*d - b*c = 1) :
    ∃ e f : ℤ, a*f - b*e = 1 ∧ |mu g a b e f| ≤ len g a b / 2 := by
  let x := mu g a b c d / len g a b
  let j := ⌊x + 1/2⌋
  have h₁ : (j:ℝ) ≤ x + 1/2 := Int.floor_le _
  have h₂ : x + 1/2 < j + 1 := Int.lt_floor_add_one _
  have hlo : ((j:ℝ)-1/2) * len g a b ≤ mu g a b c d :=
    (le_div_iff₀ hp).mp (show (j:ℝ)-1/2 ≤ x by linarith)
  have hhi : mu g a b c d ≤ ((j:ℝ)+1/2) * len g a b :=
    (div_le_iff₀ hp).mp (show x ≤ (j:ℝ)+1/2 by linarith)
  refine ⟨c-j*a,d-j*b,by linear_combination he,?_⟩
  have h : mu g a b (c-j*a) (d-j*b) = mu g a b c d - j * len g a b := by
    simp only [mu, len, row, Int.cast_sub, Int.cast_mul]
    ring
  rw [h,abs_le]
  constructor <;> linarith

lemma lagrange {g : Plane} (hg : g.det = 1) {a b c d : ℤ} (h : a*d - b*c = 1) :
    len g a b * len g c d = 1 + mu g a b c d ^ 2 := by
  rw [Matrix.det_fin_two] at hg
  have he : (a:ℝ)*d - b*c = 1 := by exact_mod_cast h
  have hd : row g a b 0*row g c d 1 - row g a b 1*row g c d 0 = 1 := by
    unfold row
    linear_combination he + ((a:ℝ)*d-b*c)*hg
  unfold len mu
  linear_combination (row g a b 0*row g c d 1-row g a b 1*row g c d 0+1)*hd

lemma dyadic {x : ℝ} (hx : 0 < x) (hu : x ≤ 2) :
    ∃ n : ℕ, 1 ≤ 4 * ((2:ℝ)^n)^2 * x ∧ ((2:ℝ)^n)^2 * x ≤ 2 := by
  rcases le_total 1 x with h | h
  · exact ⟨0,by simp; linarith,by simpa using hu⟩
  obtain ⟨n,hn,hg⟩ := exists_nat_pow_near ((one_le_div hx).mpr h) (by norm_num : (1:ℝ)<4)
  have h₁ := (le_div_iff₀ hx).mp hn
  have h₂ := (div_lt_iff₀ hx).mp hg
  rw [pow_succ] at h₂
  have he : ((2:ℝ)^n)^2 = (4:ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  refine ⟨n,?_⟩
  rw [he]
  constructor <;> linarith

lemma dyadic_rows {x y z : ℝ} (hx : 0 < x) (hle : x ≤ y)
    (he : x*y = 1 + z^2) (hh : |z| ≤ x/2) :
    ∃ n : ℕ, let s := (2:ℝ)^n
             s^2*x ≤ 2 ∧ y ≤ 6*s^2 := by
  have hu : z^2 ≤ (x/2)^2 := by
    rw [← sq_abs z]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hh
  have hm := mul_le_mul_of_nonneg_left hle hx.le
  have h₂ : x ≤ 2 := by nlinarith
  obtain ⟨n,hn,hb⟩ := dyadic hx h₂
  refine ⟨n,hb,?_⟩
  apply le_of_mul_le_mul_left _ hx
  have hsmall := mul_le_mul_of_nonneg_right hb hx.le
  have hn₂ : 1 ≤ ((2:ℝ)^n)^2 := by
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hu₂ := mul_le_mul_of_nonneg_right hn₂ (sq_nonneg x)
  nlinarith

def Col.mat (v : Col) : Plane :=
  !![(v.c:ℝ),(v.a:ℝ); (v.d:ℝ),(v.b:ℝ)]

theorem Col.mat_det (v : Col) : v.mat.det = 1 := by
  simpa [mat, Matrix.det_fin_two] using v.det_real

def gauge (s : ℝ) : Plane := !![s,0;0,s⁻¹]

def Reduced (g : Plane) (v : Col) (s : ℝ) (C : ℝ) :=
  ∀ i j, |(gauge s * v.mat * g) i j| ≤ C

theorem plane_reduction {g : Plane} (hg : g.det = 1) :
    ∃ v : Col, ∃ n : ℕ, Reduced g v ((2:ℝ)^n) 3 := by
  obtain ⟨a,b,hn,hmin⟩ := shortest hg
  obtain ⟨c,d,he⟩ := shortest_bezout hg hn hmin
  have hp := len_pos hg hn
  obtain ⟨e,f,hef,hmu⟩ := adjust hp he
  have hne : e ≠ 0 ∨ f ≠ 0 := by
    by_contra! h
    simp [h.1,h.2] at hef
  obtain ⟨n,ha,hb⟩ := dyadic_rows hp (hmin e f hne) (lagrange hg hef) hmu
  let s := (2:ℝ)^n
  have hs : 0 < s := by unfold s; positivity
  have u (j : Fin 2) : |s*row g a b j| ≤ 3 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    have hlu : row g a b j ^ 2 ≤ len g a b := by
      fin_cases j <;> simp [len] <;> positivity
    exact (mul_le_mul_of_nonneg_left hlu (sq_nonneg s)).trans (ha.trans (by norm_num))
  have v (j : Fin 2) : |s⁻¹*row g e f j| ≤ 3 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    rw [← div_eq_inv_mul,div_pow,div_le_iff₀ (by positivity)]
    have hlv : row g e f j ^ 2 ≤ len g e f := by
      fin_cases j <;> simp [len] <;> positivity
    exact hlv.trans (hb.trans (by change 6*s^2 ≤ _; nlinarith))
  refine ⟨⟨b,f,a,e,hef⟩,n,?_⟩
  intro i j
  change |(gauge s * _ * g) i j| ≤ 3
  fin_cases i
  · simpa [gauge,Col.mat,Matrix.mul_apply,Fin.sum_univ_two,row,mul_add,mul_assoc] using u j
  · simpa [gauge,Col.mat,Matrix.mul_apply,Fin.sum_univ_two,row,mul_add,mul_assoc] using v j


def Col.lower (v : Col) (n : ℤ) : Col where
  a := v.a
  b := v.b + n*v.a
  c := v.c
  d := v.d + n*v.c
  det := by linear_combination v.det

def shear (v : ℝ) : Plane := !![1,0;v,1]

theorem Col.lower_mat (v : Col) (n : ℤ) :
    (v.lower n).mat = shear n * v.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,mat,shear,lower,add_comm]

theorem gauge_det {s : ℝ} (hs : 0 < s) : (gauge s).det = 1 := by
  simp [gauge, Matrix.det_fin_two,hs.ne']

theorem shear_det (s : ℝ) : (shear s).det = 1 := by
  simp [shear, Matrix.det_fin_two]

theorem row_first (v : Col) (g : Plane) (s : ℝ) (j : Fin 2) :
    (gauge s * v.mat * g) 0 j = s * (v.mat*g) 0 j := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Fin.sum_univ_two,gauge,mul_add]

theorem row_second (v : Col) (g : Plane) (s : ℝ) (j : Fin 2) :
    (gauge s * v.mat * g) 1 j = (v.mat*g) 1 j / s := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Fin.sum_univ_two,gauge,mul_add,div_eq_inv_mul]

theorem Reduced.shear {v : Col} {g : Plane} {s K : ℝ}
    (h : Reduced g v s K) (hs : 0 < s) (hk : 0 ≤ K) {n : ℤ} (hn : |(n:ℝ)| ≤ s^2) :
    Reduced g (v.lower n) s (2*K) := by
  intro i j
  have h₀ := h 0 j
  have h₁ := h 1 j
  rw [row_first] at h₀
  rw [row_second] at h₁
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [row_first,Col.lower_mat,Matrix.mul_assoc]
    simpa [Matrix.mul_apply,Fin.sum_univ_two,TwoMarked.Distinguished.shear] using
      h₀.trans (show K ≤ 2*K by linarith)
  · rw [row_second,Col.lower_mat,Matrix.mul_assoc]
    have he : (TwoMarked.Distinguished.shear n * (v.mat * g)) 1 j / s =
        (n:ℝ)/s^2 * (s * (v.mat*g) 0 j) + (v.mat*g) 1 j / s := by
      rw [Matrix.mul_apply]
      simp only [TwoMarked.Distinguished.shear,Fin.sum_univ_two]
      norm_num
      field_simp
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_div,abs_of_pos (sq_pos_of_pos hs)]
    have hq := (div_le_one (sq_pos_of_pos hs)).mpr hn
    linarith [mul_le_of_le_one_left (abs_nonneg (s * (v.mat*g) 0 j)) hq]

theorem Reduced.clip {v : Col} {g : Plane} {s : ℝ} (h : Reduced g v s 3)
    {R : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ R) (hb : s ≤ 12*R) :
    ∃ n : ℕ, (2:ℝ)^n ≤ R ∧ Reduced g v ((2:ℝ)^n) 72 := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near (le_min hs hr) (by norm_num : (1:ℝ)<2)
  let d := (2:ℝ)^n
  have hd : 0 < d := by unfold d; positivity
  have hds : d ≤ s := h₁.trans (min_le_left _ _)
  have hsd : s ≤ 24*d := by
    rw [pow_succ] at h₂
    change min s R < d*2 at h₂
    rcases min_choice s R with e|e <;> linarith
  have hp := hd.trans_le hds
  refine ⟨n,h₁.trans (min_le_right _ _),?_⟩
  intro i j
  change |(gauge d * v.mat * g) i j| ≤ 72
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · have h₀ := h 0 j
    rw [row_first,abs_mul,abs_of_pos hp] at h₀
    rw [row_first,abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_right hds (abs_nonneg _)).trans (h₀.trans (by norm_num))
  · have h₁' := h 1 j
    rw [row_second,abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₁'
    rw [row_second,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith

/-- Real local change from the bounded archimedean orbit to the integral tensor. -/
def change (ρ d : ℝ) (v : ℤ) : Plane := gauge ρ * shear v * gauge d⁻¹

theorem change_det {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (v : ℤ) :
    (change ρ d v).det = 1 := by
  unfold change
  rw [Matrix.det_mul,Matrix.det_mul,gauge_det hρ,shear_det,gauge_det (inv_pos.mpr hd)]
  norm_num

theorem change_first (ρ d : ℝ) (v : ℤ) (z : Col) :
    (z.mat * change ρ d v) 0 0 = (z.c*ρ + z.a*(v:ℝ)/ρ)/d := by
  simp [Col.mat,change,gauge,shear,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  ring

theorem change_second (ρ d : ℝ) (v : ℤ) (z : Col) :
    (z.mat * change ρ d v) 0 1 = z.a*d/ρ ∧
    (z.mat * change ρ d v) 1 1 = z.b*d/ρ := by
  simp [Col.mat,change,gauge,shear,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  constructor <;> ring


def breadth (v : Col) (s : ℝ) := max (|(v.a:ℝ)| * s) (|(v.b:ℝ)| / s)

lemma Reduced.breadth_bounds {v : Col} {s ρ d K : ℝ} {u : ℤ}
    (h : Reduced (change ρ d u) v s K)
    (hρ : 0 < ρ) (hd : 0 < d) (hs : 0 < s) (hk : 0 ≤ K) :
    breadth v s ≤ K*(ρ/d) ∧ ρ/d ≤ 2*K*breadth v s := by
  let M := gauge s * v.mat * change ρ d u
  have hd' : M.det = 1 := by
    unfold M
    rw [Matrix.det_mul,Matrix.det_mul,gauge_det hs,v.mat_det,change_det hρ hd]
    norm_num
  have he₁ : |M 0 1| * (ρ/d) = |(v.a:ℝ)| * s := by
    unfold M
    rw [row_first,(change_second ρ d u v).1,abs_mul,abs_div,abs_mul,
      abs_of_pos hs,abs_of_pos hd,abs_of_pos hρ]
    field_simp
  have he₂ : |M 1 1| * (ρ/d) = |(v.b:ℝ)| / s := by
    unfold M
    rw [row_second,(change_second ρ d u v).2,abs_div,abs_div,abs_mul,
      abs_of_pos hs,abs_of_pos hd,abs_of_pos hρ]
    field_simp
  unfold breadth
  rw [←he₁,←he₂]
  have hscale := div_nonneg hρ.le hd.le
  constructor
  · exact max_le (mul_le_mul_of_nonneg_right (h 0 1) hscale)
      (mul_le_mul_of_nonneg_right (h 1 1) hscale)
  rw [Matrix.det_fin_two] at hd'
  have hdet : 1 ≤ K*|M 1 1| + |M 0 1| * K := by
    rw [← abs_one (α := ℝ)]
    conv_lhs => rw [←hd']
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (h 0 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (h 1 0) (abs_nonneg _))
  have hl := le_max_left (|M 0 1| * (ρ/d)) (|M 1 1| * (ρ/d))
  have hr := le_max_right (|M 0 1| * (ρ/d)) (|M 1 1| * (ρ/d))
  linarith [mul_le_mul_of_nonneg_right hdet hscale,
    mul_le_mul_of_nonneg_left hl hk, mul_le_mul_of_nonneg_left hr hk]

lemma Col.a_ne {v : Col} {s : ℝ} (hs : 1 ≤ s) (h : 1 < breadth v s) : v.a ≠ 0 := by
  intro ha
  have hh := v.det
  rw [ha,zero_mul,sub_zero] at hh
  have h₁ : |v.b| = 1 := by
    have hb : v.b ∣ (1:ℤ) := dvd_of_mul_left_eq v.c hh
    have hn := Nat.eq_one_of_dvd_one (Int.natAbs_dvd_natAbs.mpr hb)
    rw [←Int.natCast_natAbs,hn];rfl
  have h₂ : |(v.b:ℝ)| = 1 := by exact_mod_cast h₁
  unfold breadth at h
  rw [ha,Int.cast_zero,abs_zero,zero_mul,h₂] at h
  have hi := (div_le_one (zero_lt_one.trans_le hs)).mpr hs
  exact h.not_ge (max_le zero_le_one hi)

lemma breadth_upper {v : Col} {s : ℝ} (hs : 1 ≤ s) (h : 1 < breadth v s) :
    s ≤ breadth v s := by
  have hne := Col.a_ne hs h
  exact (le_mul_of_one_le_left (zero_le_one.trans hs) (Col.integer_gap hne)).trans
    (le_max_left _ _)

end TwoMarked.Distinguished

