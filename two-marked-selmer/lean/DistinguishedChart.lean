import Nodal
import DistinguishedRows
import TwoMarked

/-!
# From a large nodal prime to an integral distinguished chart

The first-coordinate quartic is controlled directly by integer
divisibility in the translated chart. This avoids any assertion about
rational invariance of an individual tensor coefficient.
-/
noncomputable section
namespace TwoMarked.Distinguished
open Nodal

lemma double_root {K : Type*} [Field K] {b c d : K}
    (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0) (hb : b^2-12*c ≠ 0)
    (hd : (Cubic.mk 4 b c d).discr = 0) :
    ∃ u : K, 12*u+b ≠ 0 ∧ 12*u^2+2*b*u+c = 0 ∧ 4*u^3+b*u^2+c*u+d=0 := by
  let u := (36*d-b*c)/(2*(b^2-12*c))
  have hq : 2*(b^2-12*c) ≠ 0 := mul_ne_zero h₂ hb
  have he : u*(2*(b^2-12*c)) = 36*d-b*c := div_mul_cancel₀ _ hq
  have hder : 12*u^2+2*b*u+c = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hq)
    simp only [Cubic.discr] at hd
    linear_combination (12*(u*(2*(b^2-12*c))+(36*d-b*c)) + 2*b*(2*(b^2-12*c)))*he - 36*hd
  have hx : 12*u+b ≠ 0 := by
    intro hz
    apply hb
    linear_combination (12*u+b)*hz - 12*hder
  refine ⟨u,hx,hder,?_⟩
  have h₃₆ : (36:K) ≠ 0 := by
    rw [show (36:K) = (2*3)^2 by ring]
    exact pow_ne_zero _ (mul_ne_zero h₂ h₃)
  apply mul_left_cancel₀ h₃₆
  linear_combination (12*u+b)*hder - he

lemma shifted_base (a b r s h u : ℤ) :
    let f := shifted a b r s h 0
    let t := shifted a b r s h u
    t.b = 12*u+f.b ∧ t.c = 12*u^2+2*f.b*u+f.c ∧ t.d = 4*u^3+f.b*u^2+f.c*u+f.d ∧
    f.b^2-12*f.c = (marked a b r s h).c₄ := by
  dsimp [shifted, marked, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

variable {p : ℕ} [Fact p.Prime]

lemma find_node (a b r s h : ℤ)
    (h₂ : (2:ZMod p) ≠ 0) (h₃ : (3:ZMod p) ≠ 0)
    (hc : ¬ (p:ℤ) ∣ (marked a b r s h).c₄)
    (hΔ : (p:ℤ)^2 ∣ (marked a b r s h).Δ) :
    ∃ u : ℤ, ¬ (p:ℤ) ∣ (shifted a b r s h u).b ∧
      (p:ℤ) ∣ (shifted a b r s h u).c ∧ (p:ℤ) ∣ (shifted a b r s h u).d := by
  let f := shifted a b r s h 0
  have he : (f.b:ZMod p)^2-12*(f.c:ZMod p) ≠ 0 := by
    rw [← Int.cast_pow, ← Int.cast_ofNat (R := ZMod p) (n := 12), ← Int.cast_mul,
      ← Int.cast_sub,(shifted_base a b r s h 0).2.2.2]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have hd : (Cubic.mk 4 (f.b:ZMod p) (f.c:ZMod p) (f.d:ZMod p)).discr = 0 := by
    have hdiv := (dvd_pow_self (p:ℤ) (show 2 ≠ 0 by decide)).trans hΔ
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv
    have hdis : (f.discr:ZMod p) = 0 := by
      rw [discr_eq, Int.cast_mul,hz,mul_zero]
    have h₄ : f.a = 4 := rfl
    simpa only [Cubic.discr,h₄,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,
      Int.cast_ofNat] using hdis
  obtain ⟨u,hb,hc',hd'⟩ := double_root h₂ h₃ he hd
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨eb,ec,ed,_⟩ := shifted_base a b r s h v
  refine ⟨v,?_⟩
  rw [eb,ec,ed,← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact ⟨hb,hc',hd'⟩

/-- The shear parameters, with the exact integral residuals. -/
structure Chart (p : ℕ) (a b r s h : ℤ) where
  u : ℤ
  v : ℤ
  w : ℤ
  j : ℤ
  m : ℤ
  i : ℤ
  k : ℤ
  n : ℤ
  d : ℤ
  lin : a+v+w+j = p*m
  rv : w*j-(r-u) = p*i
  sw : v*j-(s-u) = p*k
  hj : v*w-(h-u) = p*n
  zero : chart a b r s h u v w j = (p:ℤ)^2*d

lemma chart_exists (a b r s h : ℤ)
    (h₂ : (2:ZMod p) ≠ 0) (h₃ : (3:ZMod p) ≠ 0)
    (hrs : (r : ZMod p) ≠ s) (hrh : (r : ZMod p) ≠ h) (hsh : (s : ZMod p) ≠ h)
    (hc : ¬ (p:ℤ) ∣ (marked a b r s h).c₄)
    (hΔ : (p:ℤ)^2 ∣ (marked a b r s h).Δ) :
    Nonempty (Chart p a b r s h) := by
  obtain ⟨u,hb,hc',hd⟩ := find_node a b r s h h₂ h₃ hc hΔ
  obtain ⟨v,w,j,m,i,k,n,d,H⟩ := integral_chart a b r s h u h₂ hrs hrh hsh hΔ hb hc' hd
  have h0 := H 0 0 0 0
  simp only [mul_zero,zero_add,add_zero] at h0
  have hp : (p:ℤ) ≠ 0 := (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨⟨u,v,w,j,m,i,k,n,d,?_,?_,?_,?_,h0⟩⟩
  · apply mul_left_cancel₀ hp
    unfold chart at *
    linear_combination H 1 0 0 0 - h0
  · apply mul_left_cancel₀ hp
    unfold chart at *
    linear_combination H 0 1 0 0 - h0
  · apply mul_left_cancel₀ hp
    unfold chart at *
    linear_combination H 0 0 1 0 - h0
  · apply mul_left_cancel₀ hp
    unfold chart at *
    linear_combination H 0 0 0 1 - h0


variable {a b r s h : ℤ}

def form {K : Type*} [CommRing K] (a b r s h X Y : K) :=
  (X^2+a*X*Y+(s+h)*Y^2)^2 - 4*Y^2*(s*h*Y^2 + r*X^2 - b*X*Y)

lemma form_split (a b r s h u X Y w j : ℤ) :
    let B := Y*(u-s)+X*j
    let C := Y*(u-h)+X*w
    let M := Y*(a+j+w)+X
    let D := Y*(a*u+b+(u-s)*w+(u-h)*j)+X*(u-r+w*j)
    form a b r s h X Y = (Y*(B+C)-X*M)^2 - 4*Y^2*(B*C-X*D) := by
  dsimp [form]
  ring

omit [Fact p.Prime] in
lemma Chart.dvd_form (t : Chart p a b r s h) (c y : ℤ) :
    (p:ℤ)^2 ∣ form a b r s h (p*c+y*t.v) y := by
  have hB : y*(t.u-s)+(p*c+y*t.v)*t.j = p*(y*t.k+c*t.j) := by
    linear_combination y*t.sw
  have hC : y*(t.u-h)+(p*c+y*t.v)*t.w = p*(y*t.n+c*t.w) := by
    linear_combination y*t.hj
  have hM : y*(a+t.j+t.w)+(p*c+y*t.v) = p*(y*t.m+c) := by
    linear_combination y*t.lin
  have hD : y*(a*t.u+b+(t.u-s)*t.w+(t.u-h)*t.j)+(p*c+y*t.v)*(t.u-r+t.w*t.j)
      = (p:ℤ)^2*(y*t.d+c*t.i) := by
    have h₀ := t.zero
    unfold chart at h₀
    linear_combination y*h₀ + p*c*t.rv
  rw [form_split a b r s h t.u _ _ t.w t.j]
  rw [hB,hC,hM,hD]
  refine ⟨(y*(y*t.k+c*t.j+(y*t.n+c*t.w))-(p*c+y*t.v)*(y*t.m+c))^2 -
    4*y^2*((y*t.k+c*t.j)*(y*t.n+c*t.w)-(p*c+y*t.v)*(y*t.d+c*t.i)),?_⟩
  ring

def Chart.swap (t : Chart p a b r s h) : Chart p a b s r h :=
  ⟨t.u,t.w,t.v,t.j,t.m,t.k,t.i,t.n,t.d,by linear_combination t.lin,
    t.sw,t.rv,by linear_combination t.hj,by
      have hz := t.zero
      unfold chart at *
      linear_combination hz⟩

def Chart.cycle (t : Chart p a b r s h) : Chart p a b h r s :=
  ⟨t.u,t.j,t.v,t.w,t.m,t.n,t.i,t.k,t.d,by linear_combination t.lin,
    t.hj,by linear_combination t.rv,by linear_combination t.sw,by
      have hz := t.zero
      unfold chart at *
      linear_combination hz⟩


lemma form_bound {a b r s h X Y : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1)
    (hs : |s| ≤ 1) (hh : |h| ≤ 1) (hX : |X| ≤ 3) (hY : |Y| ≤ 3) :
    |form a b r s h X Y| ≤ 12^4 := by
  have hsh : |s+h| ≤ 2 := (abs_add_le s h).trans (by linarith)
  unfold form
  apply (abs_sub _ _).trans
  rw [abs_pow,abs_mul,abs_mul,abs_pow]
  apply le_trans (b := 36^2+4*3^2*27) _ (by norm_num)
  apply add_le_add
  · apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul,abs_pow]
    apply le_trans (b:=3^2+1*3*3+2*3^2) _ (by norm_num)
    gcongr
  · rw [abs_of_pos (show (0:ℝ)<4 by norm_num)]
    gcongr
    apply (abs_sub _ _).trans
    apply le_trans (add_le_add_left (abs_add_le _ _) _)
    simp only [abs_mul,abs_pow]
    apply le_trans (b:=1*1*3^2+1*3^2+1*3*3) _ (by norm_num)
    gcongr

lemma scale_form (a b r s h X Y : ℝ) {R ρ l : ℝ} (hR : 0 < R) (hp : 0 < ρ) :
    l^4 * form a b r s h X Y =
      R^4 * ρ^4 * form (a/R^2) (b/R^6) (r/R^4) (s/R^4) (h/R^4) (l*X/(R*ρ)) (l*Y*R/ρ) := by
  unfold form
  field_simp

structure Height (a b r s h : ℤ) (R : ℝ) : Prop where
  r_one : 1 ≤ R
  a_bound : |(a:ℝ)| ≤ R^2
  b_bound : |(b:ℝ)| ≤ R^6
  r_bound : |(r:ℝ)| ≤ R^4
  s_bound : |(s:ℝ)| ≤ R^4
  h_bound : |(h:ℝ)| ≤ R^4

def Avoid (a b r s h : ℤ) :=
  ∀ X Y : ℤ, X ≠ 0 ∨ Y ≠ 0 → form a b r s h X Y ≠ 0

lemma Chart.shape_bound (t : Chart p a b r s h)
    {ρ R l : ℝ} {z : Col} (hh : Height a b r s h R)
    (hρ : 0 < ρ) (hp : ρ^2 = p) (hl : 1 ≤ l)
    (hz : Reduced (change ρ R t.v) z l 3) (hu : Avoid a b r s h) :
    l ≤ 12*R := by
  have hR := zero_lt_one.trans_le hh.r_one
  have hl' := zero_lt_one.trans_le hl
  let X : ℤ := p*z.c + z.a*t.v
  have h₀ : X ≠ 0 ∨ z.a ≠ 0 := by
    by_contra! h
    have d := z.det
    have hc : z.c = 0 := by
      have e := h.1
      simp [X,h.2,(Fact.out : p.Prime).ne_zero] at e
      exact e
    simp [h.2,hc] at d
  have hX : |l*(X:ℝ)/(R*ρ)| ≤ 3 := by
    have e : l*(X:ℝ)/(R*ρ) = (gauge l * z.mat * change ρ R t.v) 0 0 := by
      rw [row_first,change_first]
      unfold X
      push_cast
      rw [←hp]
      field_simp
    rw [e]
    exact hz _ _
  have hY : |l*(z.a:ℝ)*R/ρ| ≤ 3 := by
    have e := hz 0 1
    rw [row_first,(change_second ρ R t.v z).1] at e
    convert e using 2
    ring
  have hu' : ∀ (v : ℤ) (n : ℕ), |(v:ℝ)| ≤ R^n → |(v:ℝ)/R^n| ≤ 1 := by
    intro v n hv
    rw [abs_div,abs_of_pos (by positivity : 0 < R^n)]
    exact (div_le_one (by positivity)).mpr hv
  have hF := form_bound (hu' _ _ hh.a_bound) (hu' _ _ hh.b_bound) (hu' _ _ hh.r_bound)
    (hu' _ _ hh.s_bound) (hu' _ _ hh.h_bound) hX hY
  obtain ⟨m,hm⟩ := t.dvd_form z.c z.a
  have hn := hu _ _ h₀
  change form a b r s h X z.a = (p:ℤ)^2*m at hm
  rw [hm] at hn
  have hn' : m ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have eq : form (a:ℝ) b r s h X z.a = ρ^4*m := by
    rw [show ρ^4 = (ρ^2)^2 by ring,hp]
    unfold form at hm ⊢
    exact_mod_cast hm
  have lower : ρ^4 ≤ |form (a:ℝ) b r s h X z.a| := by
    rw [eq,abs_mul,abs_of_pos (by positivity : 0 < ρ^4)]
    exact le_mul_of_one_le_right (by positivity) (Col.integer_gap hn')
  have hcalc := congrArg abs (scale_form (a:ℝ) b r s h X z.a (l:=l) hR hρ)
  rw [abs_mul,abs_of_pos (by positivity : 0 < l^4),abs_mul,
    abs_of_pos (by positivity : 0 < R^4 * ρ^4)] at hcalc
  have hle : l^4 * ρ^4 ≤ (12*R)^4 * ρ^4 := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ l^4)
      _ = _ := hcalc
      _ ≤ R^4 * ρ^4 * 12^4 := mul_le_mul_of_nonneg_left hF (by positivity)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    (le_of_mul_le_mul_right hle (by positivity))

end TwoMarked.Distinguished
