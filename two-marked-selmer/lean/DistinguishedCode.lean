import DistinguishedTensor

open Matrix
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1400000

def Col.intMat (x : Col) : Orbit.Small ℤ := !![x.c,x.a;x.d,x.b]

lemma Col.cast_mat (x : Col) (i j : Fin 2) : (x.intMat i j:ℝ) = x.mat i j := by
  fin_cases i <;> fin_cases j <;> rfl

def pushed (x y z w : Col) (T : Orbit.Mat ℤ) :=
  Orbit.transform ![x.intMat,y.intMat,z.intMat,w.intMat] T

lemma cast_pushed (x y z w : Col) (T : Orbit.Mat ℤ) :
    castTensor (pushed x y z w T) = act x.mat y.mat z.mat w.mat (castTensor T) := by
  ext i j
  simp [pushed,castTensor,act,Orbit.transform,Matrix.mul_apply,Orbit.pair,Col.cast_mat]

def pack (i j : Bool) : Fin 4 := if i then (if j then 0 else 1) else (if j then 2 else 3)

def readArray (T : Orbit.Mat ℤ) : Array4 :=
  fun e => (T (pack true e.1) (pack e.2.1 e.2.2),T (pack false e.1) (pack e.2.1 e.2.2))

lemma read_inj : Function.Injective readArray := by
  intro T U h
  have ell (i j k l : Bool) : T (pack i j) (pack k l) = U (pack i j) (pack k l) := by
    have := congrFun h (j,k,l)
    cases i
    · exact congrArg Prod.snd this
    · exact congrArg Prod.fst this
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact ell true true true true | exact ell true true true false |
      exact ell true true false true | exact ell true true false false |
      exact ell true false true true | exact ell true false true false |
      exact ell true false false true | exact ell true false false false |
      exact ell false true true true | exact ell false true true false |
      exact ell false true false true | exact ell false true false false |
      exact ell false false true true | exact ell false false true false |
      exact ell false false false true | exact ell false false false false

def Col.normal (x : Col) : Vec := (x.b,-x.a)

lemma Col.primitive_normal (x : Col) : primitive x.normal := by
  refine ⟨(x.c,x.d), ?_⟩
  simp only [dot, normal]
  linear_combination x.det

variable {p : ℕ} {a b r s h : ℤ}

theorem Chart.decode (t : Chart p a b r s h) (x y z w : Col)
    (hh : h = -r-s) {ρ : ℝ} (hρ : 0 < ρ) (hp : ρ^2=p) :
    Orbit.label (castTensor (pushed x y z w t.tensor)) = (-(a:ℝ),-(b:ℝ),(r:ℝ),(s:ℝ)) := by
  rw [cast_pushed,act_det x.mat_det y.mat_det z.mat_det w.mat_det,t.tensor_eq hρ hp,
    act_det (gauge_det hρ) (gauge_det hρ) (gauge_det hρ) (gauge_det hρ),
    act_det (shear_det _) (shear_det _) (shear_det _) (shear_det _),hh]
  push_cast
  exact recover_raw _ _ _ _

lemma peel (x y z w : Col) (T : Orbit.Mat ℤ) (e : Index) :
    (dot x.normal (readArray (pushed x y z w T) e):ℝ) =
    act 1 y.mat z.mat w.mat (castTensor T) (pack true e.1) (pack e.2.1 e.2.2) := by
  let M : Plane := !![x.b,-(x.a:ℝ);-(x.d:ℝ),x.c]
  have hM : M * x.mat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,Col.mat,Matrix.mul_apply] <;>
      first | linear_combination x.det_real | ring
  have he : act 1 y.mat z.mat w.mat (castTensor T) =
      act M 1 1 1 (castTensor (pushed x y z w T)) := by
    rw [cast_pushed,act_mul,hM,one_mul,one_mul,one_mul]
  have hI (Y : TMat) : act M 1 1 1 Y = Orbit.pair M 1 * Y := by
    change _ * (Orbit.pair (1 : Plane) 1)ᵀ = _
    rw [Orbit.pair_one,Matrix.transpose_one,Matrix.mul_one]
    rfl
  rw [he,hI]
  rcases e with ⟨i,j,k⟩
  cases i <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp [M,Orbit.pair,Orbit.hi,Orbit.lo,Matrix.one_apply,readArray,dot,Col.normal,pack,castTensor]

theorem Chart.contract (t : Chart p a b r s h) (x y z w : Col) (e : Index) :
    (dot x.normal (readArray (pushed x y z w t.tensor) e):ℝ) =
      Col.entry y z w e.1 e.2.1 e.2.2 + (t.m:ℝ)*y.den e.1*z.den e.2.1*w.den e.2.2 := by
  rw [peel]
  rcases e with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp only [act,Orbit.transform,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;>
    simp [Orbit.pair, Orbit.hi, Orbit.lo,Matrix.one_apply,Col.mat,pack,castTensor,tensor,Col.entry,Col.num,Col.den] <;>
    ring!

def factor (s t r : ℝ) (e : Index) := Col.wt s e.1 * Col.wt t e.2.1 * Col.wt r e.2.2

lemma weighted (T : Orbit.Mat ℤ) (c s t r : ℝ) (e : Index) (i : Bool) :
    coeff i c (readArray T e) * factor s t r e =
    act (gauge c) (gauge s) (gauge t) (gauge r) (castTensor T)
      (pack i e.1) (pack e.2.1 e.2.2) := by
  rw [diagonal]
  rcases e with ⟨j,k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [factor,Col.wt,pack,readArray,coeff,castTensor] <;> ring!

end TwoMarked.Distinguished
