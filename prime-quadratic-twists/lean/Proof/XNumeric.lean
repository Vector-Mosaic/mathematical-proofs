import XCycles

/-!
# Arithmetic for the finite search

Use natural-number remainders for the actual computation. Fermat's
formula for the inverse is valid even on input 0 with the field
convention for division used by the quotient steps.
-/

noncomputable section
namespace PrimeTwists.Marked11.Enumeration

abbrev Pair := ℕ × ℕ

def red (u : Pair) : Vertex := (u.1, u.2)

def num (v : Vertex) : Pair := (v.1.val, v.2.val)

theorem red_num (v : Vertex) : red (num v) = v := by simp [red, num]

def code (a : ℕ) := a % 103
def neg (a : ℕ) := 102 * a
def inv (a : ℕ) := code ((code a) ^ 101)
def quo (a b : ℕ) := code (a * inv b)

theorem code_eq (a : ℕ) : (code a : R) = (a : R) := by
  simp [code, R, ZMod.natCast_mod]

theorem neg_eq (a : ℕ) : (neg a : R) = -(a : R) := by
  rw [neg, Nat.cast_mul, show ((102:ℕ) : R) = -1 by decide +kernel, neg_one_mul]

theorem inv_eq (a : ℕ) : (inv a : R) = (a : R)⁻¹ := by
  rw [inv, code_eq, Nat.cast_pow, code_eq]
  by_cases ha : (a:R) = 0
  · simp [ha]
  apply mul_left_cancel₀ ha
  rw [mul_inv_cancel₀ ha, ← pow_succ']
  exact ZMod.pow_card_sub_one_eq_one ha

theorem quo_eq (a b : ℕ) : (quo a b : R) = (a : R) / (b : R) := by
  rw [quo, code_eq, Nat.cast_mul, inv_eq, div_eq_mul_inv]

def coefC (u : Pair) := quo (u.2*u.1^2) (1+neg u.1)
def coefB (u : Pair) := quo (u.1+neg (coefC u)) 2
def coefA (u : Pair) := code (quo ((coefB u)^2) (coefC u) + 102)
def qPoly (u : Pair) (e : ℕ) :=
  code (e^3 + coefA u * e^2 + coefB u * e + quo (coefC u) 4)

def xImage (u : Pair) (e x : ℕ) :=
  code (x + quo (3*e^2 + 2*coefA u*e + coefB u) (x + neg e))

def coord (u : Pair) (e x : ℕ) :=
  quo (xImage u e x + neg (xImage u e 0)) (xImage u e 1 + neg (xImage u e 0))

def step (u : Pair) (e : ℕ) : Pair := (coord u e u.1, coord u e u.2)

theorem c_eq (u : Pair) : (coefC u : R) = c4 (red u).1 (red u).2 := by
  simp only [coefC, c4, quo_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    neg_eq, red, sub_eq_add_neg]

theorem b_eq (u : Pair) : (coefB u : R) = cfB (red u).1 (red u).2 := by
  simp only [coefB, cfB, quo_eq, Nat.cast_add, Nat.cast_ofNat, neg_eq, c_eq, red, sub_eq_add_neg]

theorem a_eq (u : Pair) : (coefA u : R) = cfA (red u).1 (red u).2 := by
  rw [coefA,code_eq,Nat.cast_add,quo_eq,Nat.cast_pow,b_eq,c_eq,
    show ((102:ℕ):R) = -1 by decide +kernel, ← sub_eq_add_neg]
  rfl

theorem poly_eq (u : Pair) (e : ℕ) : (qPoly u e : R) = poly (red u).1 (red u).2 e := by
  simp only [qPoly, code_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,a_eq,b_eq,quo_eq,c_eq,
    Nat.cast_ofNat, poly]

theorem x_eq (u : Pair) (e x : ℕ) :
    (xImage u e x : R) = veluX (red u).1 (red u).2 e x := by
  simp only [xImage, code_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,a_eq,b_eq,quo_eq,neg_eq,
    Nat.cast_ofNat, veluX, sub_eq_add_neg]

theorem coord_eq (u : Pair) (e x : ℕ) :
    (coord u e x : R) = stepCoord (red u).1 (red u).2 e x := by
  simp only [coord, quo_eq, Nat.cast_add, neg_eq, x_eq, Nat.cast_zero, Nat.cast_one,
    stepCoord, sub_eq_add_neg]

theorem step_eq (u : Pair) (e : ℕ) : red (step u e) = stepPair (red u) e := by
  rw [step, red, coord_eq, coord_eq]; rfl

theorem step_small (u : Pair) (e : ℕ) : num (red (step u e)) = step u e := by
  have h (x : ℕ) : ((coord u e x : ℕ) : R).val = coord u e x := by
    rw [ZMod.val_natCast, coord, quo, code, Nat.mod_mod]
  simp only [step, num, red, h]

end PrimeTwists.Marked11.Enumeration
