import IncidenceRoot

/-! # Integral pencils with a repeated root

The entries of the rank-one Gram matrix are twice the two determinants
and the mixed coefficient. Extracting a primitive row supplies a
repeated root of height at most twice the entry bound. -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

abbrev Block := Fin 2 → Fin 2 → ℤ
abbrev Coeff := ℤ × ℤ
abbrev Pair := Block × Block

def det (u : Block) := u 0 0 * u 1 1 - u 0 1 * u 1 0

def inner (u v : Block) :=
  u 0 0*v 1 1 + u 1 1*v 0 0 - u 0 1*v 1 0 - u 1 0*v 0 1

def Repeated (u v : Block) : Prop :=
  det u ≠ 0 ∧ inner u v ^ 2 = 4 * det u * det v ∧
    ∀ a b : ℤ, b ≠ 0 → a • u + b • v ≠ 0

def Bounded (r : ℝ) (u : Block) : Prop := ∀ i j, |(u i j : ℝ)| ≤ r

def height (c : Coeff) := max c.1.natAbs c.2.natAbs

def comb (c : Coeff) (x : Pair) : Block := c.1 • x.1 + c.2 • x.2

def Root (c : Coeff) (x : Pair) : Prop :=
  IsCoprime c.1 c.2 ∧ comb c x ≠ 0 ∧ det (comb c x) = 0 ∧
  inner (comb c x) x.1 = 0 ∧ inner (comb c x) x.2 = 0

variable {r : ℝ} {u v : Block}

theorem det_bound (hu : Bounded r u) : |(det u:ℝ)| ≤ 2*r^2 := by
  have h : 0 ≤ r := (abs_nonneg _).trans (hu 0 0)
  unfold det
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul (hu 0 0) (hu 1 1) (by positivity) h)
    (mul_le_mul (hu 0 1) (hu 1 0) (by positivity) h)

theorem height_bound (hu : Bounded r u) {m A : ℤ} (hm : m ≠ 0)
    (ha : 2 * det u = m * A ^ 2) : (A.natAbs:ℝ) ≤ 2*r := by
  have h : 0 ≤ r := (abs_nonneg _).trans (hu 0 0)
  have h₀ : 1 ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| by have := abs_pos.mpr hm; omega)
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (le_mul_of_one_le_left (sq_nonneg _) h₀).trans
  have h₁ : 2*(det u:ℝ) = m*(A:ℝ)^2 := by exact_mod_cast ha
  rw [← abs_of_nonneg (sq_nonneg (A:ℝ)), ← abs_mul, ← h₁,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [det_bound hu]

theorem inner_comb (c : Coeff) (x : Pair) (w : Block) :
    inner (comb c x) w = c.1 * inner x.1 w + c.2 * inner x.2 w := by
  simp [inner,comb]
  ring

theorem inner_symm (u v : Block) : inner u v = inner v u := by unfold inner; ring
theorem inner_self (u : Block) : inner u u = 2 * det u := by unfold inner det; ring

theorem exists_root (hu : Bounded r u) (hv : Bounded r v) (h : Repeated u v) :
    ∃ c : Coeff, 1 ≤ height c ∧ (height c : ℝ) ≤ 2*r ∧ Root c (u,v) := by
  obtain ⟨hn,hd,hi⟩ := h
  obtain ⟨A,B,m,hA,hm,hcop,ha,hb,hc⟩ := square_pair
    (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hn)
    (b:=inner u v) (c:=2*det v) (by rw [hd]; ring)
  let c := (-B,A)
  have hp : inner (comb c (u,v)) u = 0 := by
    rw [inner_comb]
    change -B * inner u u + A * inner v u = 0
    rw [inner_symm v,inner_self,hb,ha]
    ring
  have hq : inner (comb c (u,v)) v = 0 := by
    rw [inner_comb]
    change -B * inner u v + A * inner v v = 0
    rw [inner_self,hb,hc]
    ring
  refine ⟨c,?_,?_,hcop.symm.neg_left,hi (-B) A hA,?_,hp,hq⟩
  · exact (Int.natAbs_pos.mpr hA).trans_le (le_max_right _ _)
  · simp only [c,height,Int.natAbs_neg,Nat.cast_max]
    exact max_le (height_bound hv hm hc) (height_bound hu hm ha)
  · have h : 2 * det (comb c (u,v)) = 0 := by
      rw [← inner_self,inner_comb]
      change -B*inner u (comb c (u,v)) + A*inner v (comb c (u,v)) = 0
      rw [inner_symm u, inner_symm v, hp, hq,mul_zero,mul_zero,zero_add]
    exact (mul_eq_zero.mp h).resolve_left (by decide)

theorem height_eq (c : Coeff) : (height c:ℝ) = max |(c.1:ℝ)| |(c.2:ℝ)| := by
  unfold height
  simp

theorem comb_bound {c : Coeff} {x : Pair} (h₁ : Bounded r x.1) (h₂ : Bounded r x.2) :
    Bounded (2 * height c * r) (comb c x) := by
  intro i j
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,two_mul,add_mul,height_eq]
  have hr : 0 ≤ r := (abs_nonneg _).trans (h₁ i j)
  exact add_le_add (mul_le_mul (le_max_left _ _) (h₁ _ _) (by positivity) (by positivity))
    (mul_le_mul (le_max_right _ _) (h₂ _ _) (by positivity) (by positivity))

end TwoMarked.Incidence.Pencil
