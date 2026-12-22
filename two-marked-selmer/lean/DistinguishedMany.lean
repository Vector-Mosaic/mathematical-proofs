import DistinguishedBox

open Finset
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 900000

structure Shape where
  n₀ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  n₃ : ℕ
  n₄ : ℕ
  n₅ : ℕ
  n₆ : ℕ

def dy (n : ℕ) := (2:ℝ)^n
lemma dy_one (n : ℕ) : 1 ≤ dy n := one_le_pow₀ (by norm_num)
lemma dy_pos (n : ℕ) : 0 < dy n := zero_lt_one.trans_le (dy_one n)

namespace Shape
variable (q : Shape)
def c := dy q.n₀
def s := dy q.n₁
def t := dy q.n₂
def r := dy q.n₃
def A := dy q.n₄
def B := dy q.n₅
def D := dy q.n₆

def Compatible (R h₀ : ℝ) :=
  q.c ≤ top h₀ ∧ q.s ≤ R ∧ q.t ≤ R ∧ q.r ≤ R ∧
    Block q.A q.B q.D q.s q.t q.r (wide R h₀) loss

def mark (R h₀ : ℝ) (e : Index) (z : Record) :=
  Admitted q.A q.B q.D q.s q.t q.r (wide R h₀) loss q.c (base h₀) (top h₀)
    e.1 e.2.1 e.2.2 (width R q.s q.t q.r) z

def mass := q.s^2*q.t^2*q.r^2
end Shape

def decode (z : Record) (l : Label) :=
  ∃ X : Orbit.Mat ℤ, z.2.2 = readArray X ∧
    Orbit.label (castTensor X) = (-(l.1:ℝ),-(l.2.1:ℝ),(l.2.2.1:ℝ),(l.2.2.2:ℝ))

lemma decode_unique {z : Record} {l l' : Label} (h : decode z l) (h' : decode z l') : l = l' := by
  obtain ⟨X,hX,e⟩ := h
  obtain ⟨Y,hY,e'⟩ := h'
  have := read_inj (hX.symm.trans hY)
  subst Y
  have eq := e.symm.trans e'
  simpa [Prod.ext_iff] using eq

def many (q : Shape) (R h₀ : ℝ) (l : Label) :=
  q.Compatible R h₀ ∧ ∃ S : Finset Record, q.mass ≤ (S.card:ℝ) ∧
    ∀ z ∈ S, decode z l ∧ ∃ e, q.mark R h₀ e z

def options (s : ℝ) := range (⌊s^2⌋₊+1)

lemma option_bound {s : ℝ} {n : ℕ} (h : n ∈ options s) : |((n:ℤ):ℝ)| ≤ s^2 := by
  have hn := Nat.lt_succ_iff.mp (mem_range.mp h)
  simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using
    (Nat.cast_le.mpr hn : (n:ℝ) ≤ ⌊s^2⌋₊).trans (Nat.floor_le (sq_nonneg s))

lemma options_card (s : ℝ) : s^2 ≤ ((options s).card:ℝ) := by
  simpa [options] using (Nat.lt_floor_add_one (s^2)).le

lemma lower_inj {x : Col} (hx : x.a ≠ 0) {i j : ℕ} (h : (x.lower i).b = (x.lower j).b) : i=j := by
  simp only [Col.lower,add_right_inj] at h
  exact_mod_cast mul_right_cancel₀ hx h

lemma enlarge {P : Plane} {s : ℝ} {x : Col} {A : ℝ}
    (hx : Reduced P x s A) (h : A ≤ 144) : Reduced P x s 144 :=
  fun i j => (hx i j).trans h

variable {a b u v w : ℤ} {p : ℕ} {R ρ h₀ : ℝ} {x y z d : Col}

structure Fit (g : Plane) (y : Col) (R : ℝ) (n l : ℕ) : Prop where
  reduced : Reduced g y (dy n) 72
  cutoff : dy n ≤ R
  range : dy l ≤ |(y.a:ℝ)| ∧ |(y.a:ℝ)| ≤ 2*dy l

lemma Fit.full {n l : ℕ} {g : Plane} (f : Fit g y R n l) : Reduced g y (dy n) 144 :=
  enlarge f.reduced (by norm_num)

lemma Fit.shift {n l : ℕ} {g : Plane} (f : Fit g y R n l) {i : ℕ} (hi : i ∈ options (dy n)) :
    Reduced g (y.lower i) (dy n) 144 := by
  simpa only [show (2:ℝ)*72=144 by norm_num] using f.reduced.shear (dy_pos _) (by norm_num) (option_bound hi)

lemma Fit.nonzero {n l : ℕ} {g : Plane} (f : Fit g y R n l) : y.a ≠ 0 := by
  have := (dy_pos _).trans_le f.range.1
  simpa using this

lemma Zone.order {u : ℤ} (Z : Zone ρ R h₀) {n l : ℕ}
    (f : Fit (change ρ R u) y R n l) : dy l * dy n ≤ wide R h₀ :=
  (mul_le_mul_of_nonneg_right f.range.1 (dy_pos n).le).trans
    ((le_max_left _ _).trans (Z.side_bound (dy_one n) f.full).2.1)

theorem Chart.many_codes (τ : Chart p a b u v w)
    (hh : Height a b u v w R) (hthird : w = -u-v)
    (Z : Zone ρ R h₀) (hp : ρ^2=p) {n₀ n₁ n₂ n₃ A B D : ℕ}
    (hx : Reduced (change ρ (R^2) τ.u) x (dy n₀) 144)
    (hy : Fit (change ρ R τ.v) y R n₁ A)
    (hz : Fit (change ρ R τ.w) z R n₂ B)
    (hd : Fit (change ρ R τ.j) d R n₃ D)
    (hA : dy A ≤ dy D) (hB : dy B ≤ dy D) :
    many ⟨n₀,n₁,n₂,n₃,A,B,D⟩ R h₀ (a,b,u,v) := by
  let q : Shape := ⟨n₀,n₁,n₂,n₃,A,B,D⟩
  let ns := options (dy n₁) ×ˢ options (dy n₂) ×ˢ options (dy n₃)
  have hn : q.mass ≤ (ns.card:ℝ) := by
    simp only [ns,card_product,Nat.cast_mul,Shape.mass,Shape.s,Shape.t,Shape.r,q,mul_assoc]
    exact mul_le_mul (options_card _) (mul_le_mul (options_card _) (options_card _)
      (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
  have rep (m : ℕ × ℕ × ℕ) (hm : m ∈ ns) :
      ∃ z' : Record, (TwoMarked.Distinguished.decode z' (a,b,u,v) ∧ ∃ e, q.mark R h₀ e z') ∧
        z'.2.1.1.b = (y.lower m.1).b ∧ z'.2.1.2.1.b = (z.lower m.2.1).b ∧
        z'.2.1.2.2.b = (d.lower m.2.2).b := by
    simp only [ns,mem_product] at hm
    obtain ⟨e,z',adm,hV,_,ey,ez,ed⟩ :=
      τ.boxed hh Z hp (dy_one _) (dy_one _) (dy_one _) (dy_one _) hx
        (hy.shift hm.1) (hz.shift hm.2.1) (hd.shift hm.2.2) hy.range hz.range hd.range
    exact ⟨z',⟨⟨_,hV,τ.decode _ _ _ _ hthird Z.rho_pos hp⟩,e,adm⟩,ey,ez,ed⟩
  let : Nonempty Record := ⟨((0,0),(x,y,z),fun _ => (0,0))⟩
  choose! f hf eq using rep
  have hin : Set.InjOn f ↑ns := by
    intro i hi j hj hij
    have u := eq i hi
    rw [hij] at u
    have v := eq j hj
    exact Prod.ext (lower_inj hy.nonzero (u.1.symm.trans v.1))
      (Prod.ext (lower_inj hz.nonzero (u.2.1.symm.trans v.2.1))
        (lower_inj hd.nonzero (u.2.2.symm.trans v.2.2)))
  have hxc := Z.normal (dy_one _) hx
  refine ⟨⟨(breadth_upper (dy_one _) hxc.1).trans hxc.2.2,hy.cutoff,hz.cutoff,hd.cutoff,
    ⟨dy_one _,dy_one _,dy_one _,dy_one _,dy_one _,dy_one _,Z.order hy,Z.order hz,Z.order hd,
      hA,hB,loss_pos⟩⟩,ns.image f,by rw [card_image_iff.mpr hin]; exact hn,?_⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact hf i hi

end TwoMarked.Distinguished
