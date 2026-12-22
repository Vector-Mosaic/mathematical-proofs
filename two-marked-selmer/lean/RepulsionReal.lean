import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A real gap for integral points on a short Weierstrass equation

Two points on one monotonicity branch, on the same side of the inflection,
cannot have both a large horizontal gap and small ordinates. The argument
works uniformly as the discriminant approaches zero. It uses the divided
difference of the cubic, without locating any of its roots. -/

noncomputable section
namespace TwoMarked.Repulsion

/-- Zero may be assigned to either sign. -/
def Aligned (x z : ℝ) : Prop := (0 ≤ x ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ z ≤ 0)

lemma Aligned.symm {x z : ℝ} (h : Aligned x z) : Aligned z x :=
  h.imp And.symm And.symm

lemma Aligned.abs_add {x z : ℝ} (h : Aligned x z) : |x + z| = |x| + |z| := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg (add_nonneg h₁ h₂)]
  · rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos (add_nonpos h₁ h₂), neg_add]

private lemma ordered_secant {x z A : ℝ} (hx : Aligned x z)
    (hf : Aligned (3*x^2+A) (3*z^2+A)) (hzx : z ≤ x) :
    |x-z| ≤ max |x| |z| ∧ |x-z| * max |x| |z| ≤ |x^2+x*z+z^2+A| := by
  rw [abs_of_nonneg (sub_nonneg.mpr hzx)]
  rcases hx with ⟨hx,hz⟩ | ⟨hx,hz⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hz, max_eq_left hzx]
    refine ⟨by linarith, ?_⟩
    rcases hf with ⟨_,hf⟩ | ⟨hf,_⟩
    · apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hzx) hz]
    · apply le_trans _ (neg_le_abs _)
      nlinarith [mul_nonneg (sub_nonneg.mpr hzx) (add_nonneg hx hz)]
  · rw [abs_of_nonpos hx, abs_of_nonpos hz, max_eq_right (neg_le_neg hzx)]
    refine ⟨by linarith, ?_⟩
    rcases hf with ⟨hf,_⟩ | ⟨_,hf⟩
    · apply le_trans _ (le_abs_self _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzx) hx]
    · apply le_trans _ (neg_le_abs _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzx) (add_nonpos hx hz)]

lemma secant {x z A : ℝ} (hx : Aligned x z) (hf : Aligned (3*x^2+A) (3*z^2+A)) :
    |x-z| ≤ max |x| |z| ∧ |x-z| * max |x| |z| ≤ |x^2+x*z+z^2+A| := by
  rcases le_total z x with h | h
  · exact ordered_secant hx hf h
  · rw [abs_sub_comm, max_comm, show x^2+x*z+z^2+A = z^2+z*x+x^2+A by ring]
    exact ordered_secant hx.symm hf.symm h

/-- The dyadic scale T measures the variables of weights 2, 4 and 6.
We only need the lower approximation from one of the two points. -/
def AtScale (A B x T : ℝ) : Prop :=
  |x| ≤ T^2 ∧ |A| ≤ T^4 ∧ |B| ≤ T^6 ∧
  (T = 1 ∨ T^2 ≤ 4*|x| ∨ T^4 ≤ 16*|A| ∨ T^6 ≤ 64*|B|)

private lemma scale_bound {d X C A B T Y : ℝ}
    (hd : 0 ≤ d) (hdx : d ≤ X) (hxc : d*X ≤ C) (hcy : d*C ≤ Y^2)
    (ha : |A| ≤ C+3*X^2) (hb : |B| ≤ Y^2+X^3+|A| *X)
    (ht : T = 1 ∨ T^2 ≤ 4*X ∨ T^4 ≤ 16*|A| ∨ T^6 ≤ 64*|B|)
    (hy : 1 ≤ Y) : d * T ≤ 3*Y := by
  have hx : 0 ≤ X := hd.trans hdx
  have hc : 0 ≤ C := (mul_nonneg hd hx).trans hxc
  have hy' : 0 ≤ Y := by linarith
  have h₂ : d^2*X ≤ Y^2 := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxc hd).trans hcy
  have h₃ : d^3 ≤ Y^2 := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hdx (sq_nonneg d)).trans h₂
  have h₄ : d^4 * |A| ≤ 4 * (Y^2)^2 := calc
    _ ≤ d^4 * (C+3*X^2) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = d^3 * (d*C) + 3*(d^2*X)^2 := by ring
    _ ≤ (Y^2)*(Y^2)+3*(Y^2)^2 := by
      gcongr
    _ = _ := by ring
  have h₆ : d^6 * |B| ≤ 6 * (Y^2)^3 := calc
    _ ≤ d^6 * (Y^2+X^3+|A| *X) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (d^3)^2*Y^2 + (d^2*X)^3 + (d^4*|A|)*(d^2*X) := by ring
    _ ≤ (Y^2)^2*Y^2 + (Y^2)^3 + 4*(Y^2)^2*Y^2 := by
      gcongr
    _ = _ := by ring
  rcases ht with rfl | ht | ht | ht
  · rw [mul_one]
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg Y)]
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg d)]
  · apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ d^4 by positivity), h₄,
      show 0 ≤ Y^4 by positivity]
  · apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ d^6 by positivity), h₆,
      show 0 ≤ Y^6 by positivity]

/-- Coarse spacing. If the ordinates are bounded by Y, the abscissas
have diameter at most 3Y/T on each branch. -/
theorem span_bound {A B x y z w T Y : ℝ}
    (hp : y^2 = x^3+A*x+B) (hq : w^2 = z^3+A*z+B)
    (hx : Aligned x z) (hf : Aligned (3*x^2+A) (3*z^2+A))
    (ht : AtScale A B x T) (hy : 1 ≤ Y) (hpy : |y| ≤ Y) (hqw : |w| ≤ Y) :
    |x-z| * T ≤ 3*Y := by
  let X := max |x| |z|
  let C := |x^2+x*z+z^2+A|
  have hX : |x| ≤ X := le_max_left _ _
  have hZ : |z| ≤ X := le_max_right _ _
  have hX₀ := (abs_nonneg x).trans hX
  have hy₂ := pow_le_pow_left₀ (abs_nonneg y) hpy 2
  have hw₂ := pow_le_pow_left₀ (abs_nonneg w) hqw 2
  obtain ⟨hdx, hxc⟩ := secant hx hf
  apply scale_bound (A:=A) (B:=B) (abs_nonneg _) hdx hxc _ _ _ _ hy
  · rw [← abs_mul, show (x-z)*(x^2+x*z+z^2+A) = y^2-w^2 by rw [hp,hq]; ring]
    rw [sq_abs] at hy₂ hw₂
    rw [abs_sub_le_iff]
    exact ⟨by linarith [sq_nonneg w], by linarith [sq_nonneg y]⟩
  · have hf₁ : |x^2+x*z+z^2| ≤ 3*X^2 := by
      calc
        _ ≤ |x^2| + |x*z| + |z^2| := (abs_add_le _ _).trans
          (add_le_add_left (abs_add_le _ _) _)
        _ ≤ X^2 + X*X + X^2 := by rw [abs_pow,abs_mul,abs_pow]; gcongr
        _ = _ := by ring
    calc
      _ = |x^2+x*z+z^2+A-(x^2+x*z+z^2)| := by rw [add_sub_cancel_left]
      _ ≤ C + |x^2+x*z+z^2| := abs_sub _ _
      _ ≤ _ := by gcongr
  · calc
      _ = |(y^2-x^3)-A*x| := by rw [hp]; ring_nf
      _ ≤ |y^2| + |x^3| + |A*x| := (abs_sub _ _).trans
        (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by rw [abs_pow,abs_pow,abs_mul]; gcongr
  · rcases ht.2.2.2 with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.trans (by gcongr)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

private lemma bin_width {L : ℕ} {a b : ℝ} (h : |a-b| ≤ 3*L)
    (heq : (⌊a⌋ : ZMod (3*L+1)) = (⌊b⌋ : ZMod (3*L+1))) : |a-b| ≤ 1 := by
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp heq)
  have hw : |(⌊b⌋:ℝ) - (⌊a⌋:ℝ)| < 3*L+1 := by
    rw [abs_sub_le_iff] at h
    rw [abs_sub_lt_iff]
    constructor <;> linarith [Int.floor_le a, Int.floor_le b,
      Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  have hw' : |⌊b⌋-⌊a⌋| < 3*(L:ℤ)+1 := by exact_mod_cast hw
  have eq := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [abs_lt] at hw'; omega))
  have hu := Int.floor_le b
  have hv := Int.lt_floor_add_one b
  rw [eq] at hu hv
  rw [abs_sub_le_iff]
  constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]

/-- Refine by the floor of LTx/Y modulo 3L+1. The diameter of a coarse
cell excludes wrap-around. The number of colours is independent of T/Y. -/
theorem chord_gap {A B x y z w T Y : ℝ} {L : ℕ}
    (hp : y^2 = x^3+A*x+B) (hq : w^2 = z^3+A*z+B)
    (hx : Aligned x z) (hf : Aligned (3*x^2+A) (3*z^2+A))
    (hs : Aligned y w) (ht : AtScale A B x T) (hz : |z| ≤ T^2)
    (ht₀ : 0 ≤ T) (hy : 1 ≤ Y)
    (hpy : |y| ≤ Y) (hqw : |w| ≤ Y) (hpy' : Y ≤ 2*|y|) (hqw' : Y ≤ 2*|w|)
    (hd : x ≠ z)
    (heq : (⌊x*T*L/Y⌋ : ZMod (3*L+1)) = (⌊z*T*L/Y⌋ : ZMod (3*L+1))) :
    ((L:ℝ)^2-2)*T^2 ≤ ((y+w)/(x-z))^2 - x - z := by
  have hy₀ : 0 < Y := by linarith
  have hspan := span_bound hp hq hx hf ht hy hpy hqw
  have hform : |x*T*L/Y - z*T*L/Y| = |x-z| *T*L/Y := by
    rw [← sub_div, ← sub_mul, ← sub_mul, abs_div, abs_mul, abs_mul,
      abs_of_nonneg ht₀, abs_of_pos hy₀, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
  have hsmall := bin_width (L:=L) (a:=x*T*L/Y) (b:=z*T*L/Y)
    (by rw [hform, div_le_iff₀ hy₀]; linarith [mul_le_mul_of_nonneg_right hspan (Nat.cast_nonneg (α:=ℝ) L)]) heq
  rw [hform, div_le_iff₀ hy₀] at hsmall
  have hslope : T*L ≤ |(y+w)/(x-z)| := by
    rw [abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hd)), hs.abs_add]
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hslope 2
  rw [sq_abs] at hsq
  linarith [ht.1, le_abs_self x, le_abs_self z]

private lemma choose_scale {A B x : ℝ} {N : ℕ}
    (hx : |x| ≤ ((2:ℝ)^N)^2) (ha : |A| ≤ ((2:ℝ)^N)^4) (hb : |B| ≤ ((2:ℝ)^N)^6) :
    ∃ n : Fin (N+1), AtScale A B x (2^n.val) := by
  let p (j : ℕ) : Prop := |x| ≤ ((2:ℝ)^j)^2 ∧ |A| ≤ ((2:ℝ)^j)^4 ∧ |B| ≤ ((2:ℝ)^j)^6
  have he : ∃ n, p n := ⟨N,hx,ha,hb⟩
  classical
  obtain ⟨h₁,h₂,h₃⟩ := Nat.find_spec he
  refine ⟨⟨Nat.find he,Nat.lt_succ_of_le (Nat.find_min' he ⟨hx,ha,hb⟩)⟩,h₁,h₂,h₃,?_⟩
  dsimp
  cases hv : Nat.find he with
  | zero => simp
  | succ k =>
    have h : ¬p k := Nat.find_min he (by omega)
    unfold p at h
    rw [pow_succ]
    push Not at h
    by_cases h₁ : |x| ≤ ((2:ℝ)^k)^2
    · by_cases h₂ : |A| ≤ ((2:ℝ)^k)^4
      · exact .inr (.inr (.inr (by linarith [h h₁ h₂])))
      · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inl (by linarith))

/-- A dyadic scale for each ordinate and each curve-point pair,
three signs, and one fine positional colour. -/
abbrev ArchIndex (N L : ℕ) :=
  Fin (N+1) × Fin (3*N+1) × Bool × Bool × Bool × ZMod (3*L+1)

def ArchSpec {N L : ℕ} (A B x y : ℝ) (i : ArchIndex N L) : Prop :=
  let T := (2:ℝ)^i.1.val
  let Y := (2:ℝ)^i.2.1.val
  AtScale A B x T ∧ |y| ≤ Y ∧ Y ≤ 2*|y| ∧
  i.2.2.1 = decide (0 ≤ x) ∧ i.2.2.2.1 = decide (0 ≤ 3*x^2+A) ∧
  i.2.2.2.2.1 = decide (0 ≤ y) ∧ i.2.2.2.2.2 = (⌊x*T*L/Y⌋ : ZMod (3*L+1))

theorem exists_archIndex {A B x y : ℝ} {N : ℕ} (L : ℕ)
    (hx : |x| ≤ ((2:ℝ)^N)^2) (ha : |A| ≤ ((2:ℝ)^N)^4) (hb : |B| ≤ ((2:ℝ)^N)^6)
    (hy₁ : 1 ≤ |y|) (hy : |y| ≤ ((2:ℝ)^N)^3) :
    ∃ i : ArchIndex N L, ArchSpec A B x y i := by
  obtain ⟨n,hn⟩ := choose_scale hx ha hb
  have he : ∃ j : ℕ, |y| ≤ (2:ℝ)^j := ⟨3*N,by rw [mul_comm, pow_mul]; exact hy⟩
  let j : Fin (3*N+1) := ⟨Nat.find he, Nat.lt_succ_of_le
    (Nat.find_min' he (by rw [mul_comm, pow_mul]; exact hy))⟩
  have hj : (2:ℝ)^j.val ≤ 2*|y| := by
    dsimp [j]
    cases hv : Nat.find he with
    | zero => rw [pow_zero]; linarith
    | succ k =>
      have h : ¬ |y| ≤ (2:ℝ)^k := Nat.find_min he (by omega)
      rw [pow_succ]
      linarith
  exact ⟨(n,j,decide (0 ≤ x),decide (0 ≤ 3*x^2+A),decide (0 ≤ y),
    ⌊x*2^n.val*L/2^j.val⌋),hn,Nat.find_spec he,hj,rfl,rfl,rfl,rfl⟩

lemma aligned_of_decide {x z : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ z)) :
    Aligned x z := by
  by_cases hx : 0 ≤ x
  · exact .inl ⟨hx,of_decide_eq_true (h.symm.trans (decide_eq_true hx))⟩
  · exact .inr ⟨le_of_not_ge hx, le_of_not_ge (fun hz =>
      hx (of_decide_eq_true (h.trans (decide_eq_true hz))))⟩

theorem arch_gap {A B x y z w : ℝ} {N L : ℕ} {i : ArchIndex N L}
    (hp : y^2 = x^3+A*x+B) (hq : w^2 = z^3+A*z+B)
    (hP : ArchSpec A B x y i) (hQ : ArchSpec A B z w i)
    (hd : (x,y) ≠ (z,w)) :
    x ≠ z ∧ ((L:ℝ)^2-2)*((2:ℝ)^i.1.val)^2 ≤ ((y+w)/(x-z))^2 - x - z := by
  obtain ⟨ht,hy,hy',hs,hf,hs',he⟩ := hP
  obtain ⟨htz,hw,hw',hsz,hfz,hsw,hew⟩ := hQ
  have hsign := aligned_of_decide (hs'.symm.trans hsw)
  have h : x ≠ z := by
    intro heq
    apply hd
    apply Prod.ext heq
    change y = w
    rw [heq, ← hq] at hp
    rcases hsign with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> nlinarith
  exact ⟨h,chord_gap (L:=L) hp hq (aligned_of_decide (hs.symm.trans hsz))
    (aligned_of_decide (hf.symm.trans hfz)) hsign ht htz.1 (by positivity)
    (one_le_pow₀ (by norm_num)) hy hw hy' hw' h (he.symm.trans hew)⟩

end TwoMarked.Repulsion
