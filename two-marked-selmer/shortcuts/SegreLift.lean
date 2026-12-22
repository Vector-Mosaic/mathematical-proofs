import Mathlib

/-!
# Lifting a biquadratic off the Segre surface

The shift is forced by the final coordinate of (A + tJ)L.  The other
three coordinates then recover the two partials and twice the value of
the biquadratic.  The last test uses the full lattice, including the
pairing of two different lifts.
-/

open Matrix

namespace SegreLift

abbrev Vec := Fin 4 → ℤ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

def L (x y : ℤ) : Vec := ![1, y, x, x*y]

def J : Mat := !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

theorem segre (v : Vec) : v ⬝ᵥ J *ᵥ v = 2 * (v 0 * v 3 - v 1 * v 2) := by
  simp [J, mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Rows are indexed by the power of x, columns by the power of y. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

namespace Form

variable (F : Form) (x y t : ℤ)

def eval := F.a + F.b*y + F.c*y^2 + x*(F.d + F.e*y + F.f*y^2) +
  x^2*(F.g + F.h*y + F.i*y^2)

def dx := F.d + F.e*y + F.f*y^2 + 2*x*(F.g + F.h*y + F.i*y^2)

def dy := F.b + 2*F.c*y + x*(F.e + 2*F.f*y) + x^2*(F.h + 2*F.i*y)

/-- Identify the linear terms and control a change of lifts modulo p. -/
theorem taylor (p u v : ℤ) :
    p^2 ∣ F.eval (x+p*u) (y+p*v) - F.eval x y - p*(u*F.dx x y + v*F.dy x y) := by
  refine ⟨u^2*(F.g+F.h*y+F.i*y^2) + v^2*(F.c+F.f*x+F.i*x^2) +
    u*v*(F.e+2*F.f*y+2*F.h*x+4*F.i*x*y) +
    p*u*v*(u*(F.h+2*F.i*y)+v*(F.f+2*F.i*x)) + p^2*u^2*v^2*F.i, ?_⟩
  unfold eval dx dy
  ring

/-- Vanishing modulo p² at every lift is precisely the original test
on the value and the two derivatives at a single lift. -/
theorem all_lifts {p : ℤ} (hp : 0 < p) :
    (∀ u v : ℤ, p^2 ∣ F.eval (x+p*u) (y+p*v)) ↔
      p^2 ∣ F.eval x y ∧ p ∣ F.dx x y ∧ p ∣ F.dy x y := by
  constructor
  · intro h
    have hf : p^2 ∣ F.eval x y := by simpa using h 0 0
    have k (u v : ℤ) : p ∣ u*F.dx x y + v*F.dy x y := by
      have h₁ := (h u v).sub hf
      have h₂ := (dvd_sub_right h₁).mp (F.taylor x y p u v)
      rw [sq] at h₂
      exact Int.dvd_of_mul_dvd_mul_left hp.ne' h₂
    exact ⟨hf, by simpa using k 1 0, by simpa using k 0 1⟩
  · rintro ⟨hf,hx,hy⟩ u v
    have k : p^2 ∣ p*(u*F.dx x y + v*F.dy x y) := by
      rw [sq]
      exact mul_dvd_mul (dvd_refl _)
        ((dvd_mul_of_dvd_right hx _).add (dvd_mul_of_dvd_right hy _))
    exact (dvd_sub_left hf).mp ((dvd_sub_left k).mp (F.taylor x y p u v))

def A : Mat := !![2*F.a, F.b, F.d, 0;
                     F.b, 2*F.c, F.e, F.f;
                     F.d, F.e, 2*F.g, F.h;
                     0, F.f, F.h, 2*F.i]

def D : Mat := F.A + t • J

theorem symmetric : (F.D t)ᵀ = F.D t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def shift := -(F.f*y + F.h*x + 2*F.i*x*y)

theorem shift_formula : F.shift x y = -((F.A *ᵥ L x y) 3) := by
  simp [shift,A,L,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem coordinates :
    F.D t *ᵥ L x y =
      let r := t - F.shift x y
      ![2*F.eval x y - x*F.dx x y - y*F.dy x y + x*y*r,
        F.dy x y - x*r, F.dx x y - y*r, r] := by
  ext i
  fin_cases i <;>
    simp [D,A,J,L,shift,dx,dy,eval,mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem quadratic : L x y ⬝ᵥ F.D t *ᵥ L x y = 2*F.eval x y := by
  rw [coordinates]
  simp [L, dotProduct, Fin.sum_univ_four]
  ring

variable {p : ℤ}

/-- Here p can be any integer relatively prime to two. -/
theorem annihilate_iff (odd : IsCoprime p 2) :
    (∀ j, p ∣ (F.D t *ᵥ L x y) j) ↔
      p ∣ F.eval x y ∧ p ∣ F.dx x y ∧ p ∣ F.dy x y ∧ p ∣ t - F.shift x y := by
  rw [coordinates]
  let r := t - F.shift x y
  constructor
  · intro h
    have hr : p ∣ r := h 3
    have hx : p ∣ F.dx x y := (dvd_sub_left (dvd_mul_of_dvd_right hr y)).mp (h 2)
    have hy : p ∣ F.dy x y := (dvd_sub_left (dvd_mul_of_dvd_right hr x)).mp (h 1)
    refine ⟨odd.dvd_of_dvd_mul_left ?_, hx, hy, hr⟩
    exact (dvd_sub_left (dvd_mul_of_dvd_right hx x)).mp <|
      (dvd_sub_left (dvd_mul_of_dvd_right hy y)).mp <|
      (dvd_add_left (dvd_mul_of_dvd_right hr (x*y))).mp (h 0)
  · rintro ⟨hf,hx,hy,hr⟩ j
    fin_cases j
    · exact (((dvd_mul_of_dvd_right hf 2).sub (dvd_mul_of_dvd_right hx x)).sub
        (dvd_mul_of_dvd_right hy y)).add (dvd_mul_of_dvd_right hr (x*y))
    · exact hy.sub (dvd_mul_of_dvd_right hr x)
    · exact hx.sub (dvd_mul_of_dvd_right hr y)
    · exact hr

theorem unique_shift (hp : 0 < p) (odd : IsCoprime p 2) :
    (p ∣ F.eval x y ∧ p ∣ F.dx x y ∧ p ∣ F.dy x y) ↔
      ∃! t : ℤ, (0 ≤ t ∧ t < p) ∧ ∀ j, p ∣ (F.D t *ᵥ L x y) j := by
  constructor
  · rintro ⟨hf,hx,hy⟩
    refine ⟨F.shift x y % p, ⟨⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,
      (F.annihilate_iff x y _ odd).mpr ⟨hf,hx,hy,Int.modEq_iff_dvd.mp
        (Int.mod_modEq _ _).symm⟩⟩, ?_⟩
    rintro t ⟨⟨lo,hi⟩,h⟩
    have k := (F.annihilate_iff x y t odd).mp h
    have e := Int.modEq_iff_dvd.mpr k.2.2.2
    exact (Int.emod_eq_of_lt lo hi).symm.trans e.symm
  · rintro ⟨t,⟨_,h⟩,_⟩
    obtain ⟨hf,hx,hy,_⟩ := (F.annihilate_iff x y t odd).mp h
    exact ⟨hf,hx,hy⟩

end Form

def N (p : ℤ) (l : Vec) : Set Vec :=
  {v | ∃ (a : ℤ) (b : Vec), v = a • l + p • b}

theorem lattice (M : Mat) (symm : Mᵀ = M) (l : Vec) {p : ℤ} (hp : 0 < p) :
    (∀ v ∈ N p l, ∀ w ∈ N p l, p^2 ∣ v ⬝ᵥ M *ᵥ w) ↔
      p^2 ∣ l ⬝ᵥ M *ᵥ l ∧ ∀ j, p ∣ (M *ᵥ l) j := by
  constructor
  · intro h
    have hl : l ∈ N p l := ⟨1,0,by simp⟩
    refine ⟨h l hl l hl, fun j => ?_⟩
    let e : Vec := Pi.single j 1
    have k := h (p • e) ⟨0,e,by simp⟩ l hl
    rw [sq, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul] at k
    exact Int.dvd_of_mul_dvd_mul_left hp.ne' k
  · rintro ⟨h,hj⟩ _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
    have hr (u : Vec) : p ∣ u ⬝ᵥ M *ᵥ l :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hj j) (u j)
    have hl : p ∣ l ⬝ᵥ M *ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, symm, dotProduct_comm]
      exact hr d
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [sq] at h ⊢
    refine Dvd.dvd.add (Dvd.dvd.add ?_ ?_) (Dvd.dvd.add ?_ ?_)
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
    · exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hl _)
    · exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) (hr b)) _
    · exact mul_dvd_mul (dvd_refl _) (dvd_mul_right _ _)

/-- Exactly the three conditions defining the projected lattice of forms. -/
theorem projected_iff (F : Form) (x y : ℤ) {p : ℤ} (hp : 0 < p) (odd : IsCoprime p 2) :
    (p^2 ∣ F.eval x y ∧ p ∣ F.dx x y ∧ p ∣ F.dy x y) ↔
      ∃! t : ℤ, (0 ≤ t ∧ t < p) ∧
        ∀ v ∈ N p (L x y), ∀ w ∈ N p (L x y), p^2 ∣ v ⬝ᵥ F.D t *ᵥ w := by
  simp only [lattice _ (F.symmetric _) _ hp, F.quadratic]
  constructor
  · rintro ⟨hf,hx,hy⟩
    obtain ⟨t,⟨hr,ht⟩,hu⟩ := (F.unique_shift x y hp odd).mp
      ⟨(dvd_pow_self _ (show 2 ≠ 0 by decide)).trans hf,hx,hy⟩
    exact ⟨t, ⟨hr,dvd_mul_of_dvd_right hf _,ht⟩,fun s hs => hu s ⟨hs.1,hs.2.2⟩⟩
  · rintro ⟨t,⟨_,hf,ht⟩,_⟩
    obtain ⟨_,hx,hy,_⟩ := (F.annihilate_iff x y t odd).mp ht
    exact ⟨odd.pow_left.dvd_of_dvd_mul_left hf,hx,hy⟩

/-! ## Loss from the shape of the rank-four lattice -/

/-- The contribution from the shortest length and all ten matrix entries. -/
def loss (a b c d : ℝ) :=
  a^2 * max 1 (a*a) * max 1 (a*b) * max 1 (a*c) * max 1 (a*d) *
        max 1 (b*b) * max 1 (b*c) * max 1 (b*d) *
        max 1 (c*c) * max 1 (c*d) * max 1 (d*d)

private lemma logmax {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h,max_eq_left (Real.log_le_log hy h)]

private lemma ordered {u v w z : ℝ}
    (h : u + v + w + z = 0) (h₁ : u ≤ v) (h₂ : v ≤ w) (h₃ : w ≤ z) :
    2*u + max 0 (u+u) + max 0 (u+v) + max 0 (u+w) + max 0 (u+z) +
        max 0 (v+v) + max 0 (v+w) + max 0 (v+z) +
        max 0 (w+w) + max 0 (w+z) + max 0 (z+z) =
      2 * max (-u) (max (max z (w+z)) (u+z+max z (w+z))) ∧
    3 * (2 * max (-u) (max (max z (w+z)) (u+z+max z (w+z)))) ≤ 10 * max z (w+z) := by
  rw [max_eq_left (show u + u ≤ 0 by linarith),
      max_eq_left (show u + v ≤ 0 by linarith),
      max_eq_left (show u + w ≤ 0 by linarith),
      max_eq_right (show 0 ≤ v + z by linarith),
      max_eq_right (show 0 ≤ w + z by linarith),
      max_eq_right (show 0 ≤ z + z by linarith)]
  simp only [max_def]
  grind

/-- Section C. Pair the reciprocal off-diagonal products. The exact formula
bounds the loss to the third power by the tenth power of the incidence scale. -/
theorem loss_bound {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : a*b*c*d = 1) :
    let τ := max d (c*d)
    loss a b c d = max (1/a) (max τ (a*d*τ)) ^ 2 ∧ (loss a b c d)^3 ≤ τ^10 := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hd := hc.trans_le hcd
  have hsum := congrArg Real.log h
  simp (disch := positivity) only [Real.log_mul, Real.log_one] at hsum
  obtain ⟨hi,he⟩ := ordered hsum (Real.log_le_log ha hab)
    (Real.log_le_log hb hbc) (Real.log_le_log hc hcd)
  dsimp only
  have eq : loss a b c d = max (1/a) (max (max d (c*d)) (a*d*max d (c*d))) ^ 2 := by
    refine Real.log_injOn_pos ?_ ?_ ?_
    · rw [Set.mem_Ioi]
      unfold loss
      positivity
    · rw [Set.mem_Ioi]
      positivity
    simp (disch := positivity) only [loss, Real.log_mul, logmax, Real.log_div, Real.log_pow,
      Real.log_one, Nat.cast_ofNat, zero_sub]
    exact hi
  refine ⟨eq, ?_⟩
  rw [eq, ← Real.log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [Real.log_mul, logmax, Real.log_div, Real.log_pow,
    Real.log_one, Nat.cast_ofNat, zero_sub]
  exact he

end SegreLift

#print axioms SegreLift.Form.all_lifts
#print axioms SegreLift.Form.shift_formula
#print axioms SegreLift.Form.quadratic
#print axioms SegreLift.Form.unique_shift
#print axioms SegreLift.projected_iff
#print axioms SegreLift.loss_bound
