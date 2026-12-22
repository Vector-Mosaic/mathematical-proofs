import DistinguishedChart
import DistinguishedLifts
import OrbitCompose
import OrbitSection

/-! The labelled tensor, with integral entries and an exact label inverse. -/

open Matrix
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1400000
abbrev TMat := Orbit.Mat ℝ

def act (A B C D : Plane) (X : TMat) : TMat := Orbit.transform ![A,B,C,D] X

lemma act_mul (A B C D a b c d : Plane) (X : TMat) :
    act A B C D (act a b c d X) = act (A*a) (B*b) (C*c) (D*d) X := by
  unfold act
  rw [← Orbit.transform_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma act_det {A B C D : Plane} (ha : A.det = 1) (hb : B.det = 1)
    (hc : C.det = 1) (hd : D.det = 1) (X : TMat) :
    Orbit.label (act A B C D X) = Orbit.label X := by
  apply Orbit.label_invariant
  simp [Orbit.factor,ha,hb,hc,hd]

def rawTensor (a b r s h : ℝ) : TMat :=
  !![0,0,0,1;0,1,1,a;1,0,0,-r;0,-s,-h,b]

lemma recover_raw (a b r s : ℝ) :
    Orbit.label (rawTensor a b r s (-r-s)) = (-a,-b,r,s) := by
  let U : Plane := !![0,1;1,0]
  have he : rawTensor a b r s (-r-s) = act U 1 1 1 (Orbit.B0 a b r s) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rawTensor,Orbit.B0,act,Orbit.transform,U,Matrix.mul_apply,Fin.sum_univ_four,
        Orbit.pair,Orbit.hi,Orbit.lo,Matrix.one_apply,Fin.ext_iff]
    ring
  rw [he,act, Orbit.label_transform, Orbit.label_B0]
  norm_num [Orbit.dilate,Orbit.factor,U,Matrix.det_fin_two]

lemma translated (a b r s h u v w j : ℝ) :
    act (shear u) (shear v) (shear w) (shear j) (rawTensor a b r s h) =
      !![0,0,0,1; 0,1,1,a+v+w+j;
         1,j,w,w*j-(r-u); v,v*j-(s-u),v*w-(h-u),Nodal.chart a b r s h u v w j] := by
  ext i j'
  fin_cases i <;> fin_cases j' <;>
    simp only [act,Orbit.transform,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;>
    simp [rawTensor,shear,Orbit.pair,
      Orbit.hi,Orbit.lo,Nodal.chart] <;> ring!

lemma diagonal (x y z w : ℝ) (X : TMat) :
    act (gauge x) (gauge y) (gauge z) (gauge w) X =
      !![x*y*z*w*X 0 0, x*y*z*w⁻¹*X 0 1, x*y*z⁻¹*w*X 0 2,x*y*z⁻¹*w⁻¹*X 0 3;
       x*y⁻¹*z*w*X 1 0, x*y⁻¹*z*w⁻¹*X 1 1, x*y⁻¹*z⁻¹*w*X 1 2,x*y⁻¹*z⁻¹*w⁻¹*X 1 3;
       x⁻¹*y*z*w*X 2 0, x⁻¹*y*z*w⁻¹*X 2 1, x⁻¹*y*z⁻¹*w*X 2 2,x⁻¹*y*z⁻¹*w⁻¹*X 2 3;
       x⁻¹*y⁻¹*z*w*X 3 0, x⁻¹*y⁻¹*z*w⁻¹*X 3 1, x⁻¹*y⁻¹*z⁻¹*w*X 3 2,x⁻¹*y⁻¹*z⁻¹*w⁻¹*X 3 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [act,Orbit.transform,Matrix.mul_apply,Fin.sum_univ_four,Matrix.transpose_apply] <;>
    simp [gauge,Orbit.pair,
      Orbit.hi,Orbit.lo] <;> ring!

variable {p : ℕ} {a b r s h : ℤ}

def Chart.tensor (t : Chart p a b r s h) : Orbit.Mat ℤ :=
  !![0,0,0,1; 0,1,1,t.m; p,t.j,t.w,t.i; t.v,t.k,t.n,t.d]

def castTensor (X : Orbit.Mat ℤ) : TMat := Matrix.of fun i j => (X i j : ℝ)

theorem Chart.tensor_eq (t : Chart p a b r s h) {ρ : ℝ} (hρ : 0 < ρ) (hp : ρ^2=p) :
    castTensor t.tensor =
    act (gauge ρ) (gauge ρ) (gauge ρ) (gauge ρ)
      (act (shear t.u) (shear t.v) (shear t.w) (shear t.j) (rawTensor a b r s h)) := by
  have e1 : (a:ℝ)+t.v+t.w+t.j = ρ^2*t.m := by rw [hp]; exact_mod_cast t.lin
  have e2 : (t.w:ℝ)*t.j-(r-t.u)=ρ^2*t.i := by rw [hp]; exact_mod_cast t.rv
  have e3 : (t.v:ℝ)*t.j-(s-t.u)=ρ^2*t.k := by rw [hp]; exact_mod_cast t.sw
  have e4 : (t.v:ℝ)*t.w-(h-t.u)=ρ^2*t.n := by rw [hp]; exact_mod_cast t.hj
  have e5 : Nodal.chart (a:ℝ) b r s h t.u t.v t.w t.j = (ρ^2)^2*t.d := by
    have he := t.zero
    rw [hp]
    unfold Nodal.chart at *
    exact_mod_cast he
  rw [translated,e1,e2,e3,e4,e5,diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [castTensor,tensor,←hp] <;> field_simp

end TwoMarked.Distinguished
