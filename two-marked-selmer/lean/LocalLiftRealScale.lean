import LocalLiftRealBound
import OrbitCompose

/-! Move a uniform representative to an arbitrary height. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open TwoMarked.Orbit WeierstrassCurve.Affine Matrix

section
variable {K : Type} [Field K]
variable {a b r s x y c : K}

def zero_change (c : K) : Fin 4 → Orbit.Small K :=
  ![!![(c^5)⁻¹,0;0,c⁻¹],slot (c^2),slot (c^2),slot (c^2)]

def point_change (c : K) : Fin 4 → Orbit.Small K :=
  ![!![c,0;0,c⁻¹],slot ((c^2)⁻¹),slot ((c^2)⁻¹),slot ((c^2)⁻¹)]

lemma zero_change_factor (hc : c ≠ 0) : factor (zero_change c) = 1 := by
  simp only [factor,zero_change,slot,Matrix.det_fin_two]
  simp
  field_simp

lemma point_change_factor (hc : c ≠ 0) : factor (point_change c) * (c^2)^3 = 1 := by
  simp [factor,point_change,slot,Matrix.det_fin_two]
  field_simp

lemma diag_slot (j k z : K) : pair !![j,0;0,k] (slot z) =
    !![j*z,0,0,0; 0,j,0,0; 0,0,k*z,0; 0,0,0,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,slot,hi,lo]

lemma zero_change_eq (hc : c ≠ 0) :
    transform (zero_change c) (B0 (c^2*a) ((c^2)^3*b) ((c^2)^2*r) ((c^2)^2*s)) =
    c • B0 a b r s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transform,zero_change,pair_slots,diag_slot,B0,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp

lemma point_change_eq (hc : c ≠ 0) :
    transform (point_change c) (CQ (c^2*a) ((c^2)^2*r) ((c^2)^2*s) ((c^2)^2*x) ((c^2)^3*y)) =
    c • CQ a r s x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transform,point_change,pair_slots,diag_slot,CQ,Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp

lemma scale_class (hc : c ≠ 0) {P : (E a b r s).toAffine.Point} {B : Mat K} (h : Represents P B) :
    ∃ B' : Mat K, Represents (scalePoint (pow_ne_zero 2 hc) P) B' ∧
      ∃ g : Fin 4 → Orbit.Small K, factor g = 1 ∧ transform g B' = c • B := by
  have hn := pow_ne_zero 2 hc
  rcases h with ⟨hd,rfl⟩ | ⟨hd,x,y,H,Q,hq,hy,hc',g,hg,rfl⟩
  · exact ⟨_,Or.inl ⟨(scale_double_iff hn P).mpr hd,rfl⟩,zero_change c,zero_change_factor hc,
      zero_change_eq hc⟩
  refine ⟨c • transform g (CQ a r s x y),Or.inr ⟨mt (scale_double_iff hn P).mp hd,
    (c^2)^2*x,(c^2)^3*y,(nonsingular_scaled hn).mpr H,scalePoint hn Q,?_,
    mul_ne_zero (pow_ne_zero _ hn) hy,?_,g*point_change c,?_,?_⟩,1,factor_one,transform_one _⟩
  · rw [←scalePoint_add,←scalePoint_add,hq]
    rfl
  · convert mul_ne_zero (pow_ne_zero 6 hn) hc' using 1
    ring
  · rw [factor_mul,show factor g * factor (point_change c) * (-((c^2)^3*y)) =
        (factor g * (-y)) * (factor (point_change c) * (c^2)^3) by ring,
      hg,point_change_factor hc,one_mul]
  · rw [transform_mul,point_change_eq hc]
    simp only [transform,Matrix.mul_smul,Matrix.smul_mul]

end

variable {a b r s c : ℝ}

theorem scaled_bound [(E a b r s).IsElliptic] (hc : 0 < c)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hr : |r| ≤ 1) (hs : |s| ≤ 1)
    (P : (scaled (c^2) a b r s).Point) :
    ∃ B : Mat ℝ, Represents P B ∧
      ∃ g : Fin 4 → Orbit.Small ℝ, factor g = 1 ∧
        label (transform g B) = dilate (c^2) (a,b,r,s) ∧ ∀ i j, |transform g B i j| ≤ 64*c := by
  obtain ⟨P,rfl⟩ := (scalePoint_bijective (a:=a) (b:=b) (r:=r) (s:=s) (pow_ne_zero 2 hc.ne')).2 P
  obtain ⟨B,hB,-,hb'⟩ := bounded ha hb hr hs P
  obtain ⟨B',hB',g,hg,he⟩ := scale_class hc.ne' hB
  refine ⟨B',hB',g,hg,by rw [label_invariant hg];exact hB'.label_eq,?_⟩
  rw [he]
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb' i j) hc.le

end TwoMarked.LocalLift.RealPlace

#print axioms TwoMarked.LocalLift.RealPlace.scaled_bound
