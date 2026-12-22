import Mathlib

/-!
# Changing variables in the two-marked family

Section 2 of the short article. The discriminant is Mathlib's Sylvester
discriminant. A calculation with the four roots makes the factor 256 visible.
-/

noncomputable section
namespace D4Coordinates
open Polynomial

section Quartic
variable {K : Type*} [Field K]

/-- Monic quartic with the indicated coefficients in descending order. -/
def quartic (a b c d : K) : K[X] :=
  X^4 + (C a * X^3 + C b * X^2 + C c * X + C d)

private theorem monic_quartic (a b c d : K) : (quartic a b c d).Monic := by
  apply monic_X_pow_add
  compute_degree!

private theorem quartic_degree (a b c d : K) : (quartic a b c d).natDegree = 4 := by
  unfold quartic
  compute_degree!

/-- The two classical invariants of a monic quartic. -/
def I (a b c d : K) := 12*d - 3*a*c + b^2
def J (a b c d : K) := 72*b*d + 9*a*b*c - 27*c^2 - 27*a^2*d - 2*b^3

private def coeffVector (f : K[X]) := (f.coeff 3, f.coeff 2, f.coeff 1, f.coeff 0)

private theorem coefficients (a b c d : K) :
    coeffVector (quartic a b c d) = (a,b,c,d) := by
  norm_num [coeffVector, quartic, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- Vieta's formulas express the invariants through two products of root differences. -/
private theorem with_roots (a b c d x y z w : K)
    (h : quartic a b c d = (X-C x)*((X-C y)*((X-C z)*(X-C w)))) :
    4 * I a b c d ^ 3 - J a b c d ^ 2 =
    27 * ((x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w))^2 := by
  have e : (X-C x)*((X-C y)*((X-C z)*(X-C w))) =
      quartic (-(x+y+z+w)) (x*y+x*z+x*w+y*z+y*w+z*w)
        (-(x*y*z+x*y*w+x*z*w+y*z*w)) (x*y*z*w) := by
    simp only [quartic, map_neg, map_add, map_mul]
    ring
  rw [e] at h
  have hv := congrArg coeffVector h
  rw [coefficients, coefficients] at hv
  simp only [Prod.mk.injEq] at hv
  obtain ⟨ha,hb,hc,hd⟩ := hv
  have hi : I a b c d = ((x-z)*(y-w))^2 - (x-z)*(y-w)*((x-w)*(y-z)) +
      ((x-w)*(y-z))^2 := by
    rw [ha,hb,hc,hd]
    unfold I
    ring
  have hj : J a b c d = (2*((x-z)*(y-w)) - (x-w)*(y-z)) *
      ((x-z)*(y-w)-2*((x-w)*(y-z))) * ((x-z)*(y-w) + (x-w)*(y-z)) := by
    rw [ha,hb,hc,hd]
    unfold J
    ring
  rw [hi,hj]
  have main (u v : K) :
      4 * (u^2 - u*v + v^2)^3 - ((2*u-v)*(u-2*v)*(u+v))^2 =
        27 * ((u-v)*u*v)^2 := by ring
  rw [main]
  congr 2
  ring

private theorem split_quartic (a b c d : K) (h : (quartic a b c d).Splits) :
    27 * (quartic a b c d).discr = 4 * I a b c d ^ 3 - J a b c d ^ 2 := by
  let f := quartic a b c d
  have hd : f.natDegree = 4 := quartic_degree _ _ _ _
  have hm : f.Monic := monic_quartic _ _ _ _
  obtain ⟨x,y,z,w,hrs⟩ := Multiset.card_eq_four.mp (h.natDegree_eq_card_roots.symm.trans hd)
  have hf := h.eq_prod_roots_of_monic hm
  rw [hrs] at hf
  simp at hf
  rw [with_roots a b c d x y z w hf]
  have r := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < f.natDegree by rw [hd]; decide))
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) h, hm.leadingCoeff, hd] at r
  change 27 * f.discr = _
  norm_num [hrs] at r
  rw [← r]
  unfold f
  rw [hf]
  congr 1
  simp only [derivative_mul, map_sub, derivative_X, derivative_C, sub_zero, eval_add,
    eval_mul, eval_sub, eval_X, eval_C, one_mul, mul_one, sub_self, mul_zero,
    zero_mul, zero_add, add_zero]
  rw [← neg_sub x y, ← neg_sub x z, ← neg_sub y z, ← neg_sub x w, ← neg_sub y w,
    ← neg_sub z w]
  simp only [neg_mul, mul_neg, neg_neg, sq]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The invariant formula for the Sylvester discriminant, also for nonsplit quartics. -/
theorem quartic_discr (a b c d : K) :
    27 * (quartic a b c d).discr = 4 * I a b c d ^ 3 - J a b c d ^ 2 := by
  let i := algebraMap K (AlgebraicClosure K)
  let f := quartic a b c d
  have pos : 0 < f.degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [show f.natDegree = 4 from quartic_degree _ _ _ _]; decide)
  have mapD : i f.discr = (f.map i).discr := by
    have h := resultant_map_map f f.derivative f.natDegree (f.natDegree-1) i
    have hn : (f.map i).natDegree = f.natDegree := natDegree_map _
    rw [← derivative_map, resultant_deriv pos] at h
    have hm : f.Monic := monic_quartic _ _ _ _
    have hs := resultant_deriv (f := f.map i) (natDegree_pos_iff_degree_pos.mp
      (by rw [hn]; exact natDegree_pos_iff_degree_pos.mpr pos))
    rw [hn] at hs
    rw [hs, (hm.map i).leadingCoeff,hm.leadingCoeff] at h
    norm_num [show f.natDegree = 4 from quartic_degree _ _ _ _] at h
    exact h.symm
  apply i.injective
  change i (27 * f.discr) = _
  rw [map_mul, mapD]
  simp only [f, quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    I, J, map_add, map_sub, map_mul, map_pow, map_ofNat]
  exact split_quartic _ _ _ _ (IsAlgClosed.splits _)

end Quartic
section Labels
variable {K : Type*} [Field K] [CharZero K]

abbrev Label (R : Type*) := R × R × R × R

/-- The same ordered coefficients as in the Mathlib statement of the mean. -/
def curve {R : Type*} [CommRing R] (A : Label R) : WeierstrassCurve R :=
  let (a,b,r,s) := A
  let h := -r-s
  ⟨a, 0, b, r*s + r*h + s*h, -(r*s*h)⟩

def Φ {R : Type*} [CommRing R] (A : Label R) : Label R :=
  let (a,b,r,s) := A
  (-2*a, a^2-6*r, 2*(s-(-r-s)), 2*a*r-4*b)

def recover (c : Label K) : Label K :=
  let (c₂,c₄,c₄',c₆) := c
  let a := -c₂/2
  let r := (a^2-c₄)/6
  (a, (2*a*r-c₆)/4, r, c₄'/4-r/2)

/-- The parameter map has a polynomial inverse over every field of characteristic zero. -/
def parameters : Label K ≃ Label K where
  toFun := Φ
  invFun := recover
  left_inv := by
    rintro ⟨a,b,r,s⟩
    simp only [Φ, recover, Prod.mk.injEq]
    split_ands <;> ring
  right_inv := by
    rintro ⟨a,b,r,s⟩
    simp only [Φ, recover, Prod.mk.injEq]
    split_ands <;> ring

omit [CharZero K] in
theorem weighted_dilation (a b r s l : K) :
    Φ (l^2*a, l^6*b, l^4*r, l^4*s) =
      let c := Φ (a,b,r,s)
      (l^2*c.1, l^4*c.2.1, l^4*c.2.2.1, l^6*c.2.2.2) := by
  simp only [Φ, Prod.mk.injEq]
  split_ands <;> ring

/-- The increment identity below identifies this matrix as the linear part of Φ. -/
def jacobian {R : Type*} [CommRing R] (a r : R) : Matrix (Fin 4) (Fin 4) R :=
  !![-2, 0, 0, 0; 2*a, 0, -6, 0; 0, 0, 2, 4; 2*r, -4, 2*a, 0]

def vector {R : Type*} (c : Label R) := ![c.1,c.2.1,c.2.2.1,c.2.2.2]

theorem increment {R : Type*} [CommRing R] (a b r s i j k l : R) :
    vector (Φ (a+i,b+j,r+k,s+l)) = vector (Φ (a,b,r,s)) +
      (jacobian a r).mulVec ![i,j,k,l] + ![0,i^2,0,2*i*k] := by
  ext n
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  fin_cases n <;> simp [vector, Φ, jacobian] <;> ring

theorem jacobian_det {R : Type*} [CommRing R] (a r : R) :
    (jacobian a r).det = -192 := by
  rw [Matrix.det_succ_row_zero]
  simp [jacobian, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix]
  ring

/-- The quartic from the slope through (r,0). -/
def Q (a b r s : K) :=
  quartic (-2*a) (a^2-6*r) (2*a*r-4*b) ((s-(-r-s))^2)

/-- Here I and J become c₄ and twice c₆. The factor follows from 4 · 1728 / 27 = 256. -/
theorem discriminant (a b r s : K) :
    (Q a b r s).discr = 256 * (curve (a,b,r,s)).Δ := by
  let W := curve (a,b,r,s)
  have hI : I (-2*a) (a^2-6*r) (2*a*r-4*b) ((s-(-r-s))^2) = W.c₄ := by
    simp only [I, W, curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hJ : J (-2*a) (a^2-6*r) (2*a*r-4*b) ((s-(-r-s))^2) = 2 * W.c₆ := by
    simp only [J, W, curve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  apply mul_left_cancel₀ (show (27:K) ≠ 0 by norm_num)
  unfold Q
  rw [quartic_discr, hI, hJ]
  change _ = 27 * (256 * W.Δ)
  linear_combination -4 * W.c_relation

/-- The parameter change converts the affine equation to this cubic. -/
def cubic {R : Type*} [CommRing R] (c : Label R) (t u : R) :=
  let (c₂,c₄,c₄',c₆) := c
  u*(t*u+c₄') - (t^3+c₂*t^2+c₄*t+c₆)

variable (a b r s : K)

omit [CharZero K] in
theorem quartic_identity (t u : K) :
    (t*u + (s - (-r-s)))^2 - (Q a b r s).eval t = t * cubic (Φ (a,b,r,s)) t u := by
  simp only [Q, quartic, Φ, cubic, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Abscissa recovered by solving 2x + r − t² + at = tu + d. -/
def abscissa (a r s t u : K) := (t*u + (s - (-r-s)) - r + t^2 - a*t)/2

def fromCubic (a r s t u : K) : K × K :=
  let x := abscissa a r s t u
  (x, -t*(x-r))

def toCubic (a r s x y : K) : K × K :=
  let t := -y/(x-r)
  (t, (2*x+r-t^2+a*t-(s - (-r-s)))/t)

/-- The exact factors cancelled by the change of variables are x − r and t. -/
theorem equation_iff (t u : K) (ht : t ≠ 0) (hx : abscissa a r s t u ≠ r) :
    (curve (a,b,r,s)).toAffine.Equation (fromCubic a r s t u).1 (fromCubic a r s t u).2 ↔
      cubic (Φ (a,b,r,s)) t u = 0 := by
  let x := abscissa a r s t u
  let y := -t*(x-r)
  rw [WeierstrassCurve.Affine.equation_iff', ← mul_eq_zero_iff_left
    (show (4:K) ≠ 0 by norm_num)]
  change 4 * (y^2 + a*x*y + b*y -
    (x^3 + 0*x^2 + (r*s+r*(-r-s)+s*(-r-s))*x + -(r*s*(-r-s)))) = 0 ↔ _
  have factor : 4 * (y^2 + a*x*y + b*y -
      (x^3 + 0*x^2 + (r*s+r*(-r-s)+s*(-r-s))*x + -(r*s*(-r-s)))) =
      -(x-r)*t*cubic (Φ (a,b,r,s)) t u := by
    dsimp [x, y, abscissa, cubic, Φ]
    ring
  rw [factor, mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hx)) ht)]

theorem left_inverse (x y : K) (hx : x ≠ r) (hy : y ≠ 0) :
    let p := toCubic a r s x y
    fromCubic a r s p.1 p.2 = (x,y) := by
  let t := -y/(x-r)
  have hxr := sub_ne_zero.mpr hx
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy) hxr
  have ha : abscissa a r s t ((2*x+r-t^2+a*t-(s - (-r-s)))/t) = x := by
    unfold abscissa
    field_simp
    ring
  simp only [toCubic, fromCubic, ← show t = -y/(x-r) from rfl, ha]
  unfold t
  field_simp

theorem right_inverse (t u : K) (ht : t ≠ 0) (hx : abscissa a r s t u ≠ r) :
    let p := fromCubic a r s t u
    toCubic a r s p.1 p.2 = (t,u) := by
  let x := abscissa a r s t u
  have hxr : x-r ≠ 0 := sub_ne_zero.mpr hx
  have hi : -(-t*(x-r))/(x-r) = t := by field_simp
  simp only [fromCubic, toCubic, ← show x = abscissa a r s t u from rfl, hi]
  congr 1
  unfold x abscissa
  field_simp
  ring

/-- The two affine open subsets are explicitly isomorphic on points over every
characteristic-zero field. Both maps are rational and all denominators are nonzero. -/
def openEquiv :
    {p : K × K // (curve (a,b,r,s)).toAffine.Equation p.1 p.2 ∧ p.1 ≠ r ∧ p.2 ≠ 0} ≃
    {p : K × K // cubic (Φ (a,b,r,s)) p.1 p.2 = 0 ∧ p.1 ≠ 0 ∧
      abscissa a r s p.1 p.2 ≠ r} where
  toFun := by
    rintro ⟨⟨x,y⟩,e,hx,hy⟩
    let p := toCubic a r s x y
    have ht : p.1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hy) (sub_ne_zero.mpr hx)
    have hxy : fromCubic a r s p.1 p.2 = (x,y) := left_inverse a r s x y hx hy
    have hp : abscissa a r s p.1 p.2 ≠ r := by
      change (fromCubic a r s p.1 p.2).1 ≠ r
      rwa [hxy]
    exact ⟨p,(equation_iff a b r s p.1 p.2 ht hp).mp (by rwa [hxy]),ht,hp⟩
  invFun := by
    rintro ⟨⟨t,u⟩,e,ht,hx⟩
    exact ⟨fromCubic a r s t u,(equation_iff a b r s t u ht hx).mpr e,hx,
        mul_ne_zero (neg_ne_zero.mpr ht) (sub_ne_zero.mpr hx)⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,_,hx,hy⟩
    exact Subtype.ext (left_inverse a r s x y hx hy)
  right_inv := by
    rintro ⟨⟨t,u⟩,_,ht,hx⟩
    exact Subtype.ext (right_inverse a r s t u ht hx)

end Labels
end D4Coordinates

#print axioms D4Coordinates.parameters
#print axioms D4Coordinates.weighted_dilation
#print axioms D4Coordinates.increment
#print axioms D4Coordinates.jacobian_det
#print axioms D4Coordinates.discriminant
#print axioms D4Coordinates.quartic_identity
#print axioms D4Coordinates.openEquiv
