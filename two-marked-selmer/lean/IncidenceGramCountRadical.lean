import IncidenceGramCountPlane
import IncidenceGramSchurBasic

/-! # The nondegenerate Gram complement supplies the conic frame -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

theorem dot_add_left (x y z : Row) : dot (x+y) z = dot x z + dot y z := by
  simp [dot]
  ring

theorem dot_add_right (x y z : Row) : dot x (y+z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y x, dot_comm z x]

theorem dot_smul_left (r : ℤ) (x y : Row) : dot (r • x) y = r * dot x y := by
  simp only [dot,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot_smul_right (r : ℤ) (x y : Row) : dot x (r • y) = r * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm y x]

theorem dot_nondegenerate (x : Row) (h : ∀ y, dot x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · simpa [dot,Frame.e_apply] using h (Frame.e 3)
  · simpa [dot,Frame.e_apply] using h (Frame.e 2)
  · simpa [dot,Frame.e_apply] using h (Frame.e 1)
  · simpa [dot,Frame.e_apply] using h (Frame.e 0)

theorem D_symmetric (u v x y : Row) : D u v x y = D u v y x := by
  simp only [D,D0,alpha,gamma,dot_comm y x,dot_comm x u,dot_comm x v,
    dot_comm y u,dot_comm y v]
  ring

theorem D_first (u v y : Row) : D u v u y = 0 := by
  simp only [D,D0,delta,alpha,gamma]
  ring

theorem D_second (u v y : Row) : D u v v y = 0 := by
  simp only [D,D0,delta,alpha,gamma,dot_comm v u]
  ring

def Dmap (u v : Row) : Row →ₗ[ℤ] Row →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (D u v)
    (by intro x y z; simp only [D,D0,alpha,gamma,dot_add_left]; ring)
    (by intro r x y; simp only [D,D0,alpha,gamma,dot_smul_left,smul_eq_mul]; ring)
    (by intro x y z; simp only [D,D0,dot_add_right]; ring)
    (by intro r x y; simp only [D,D0,dot_smul_right,smul_eq_mul]; ring)

def Cmap (u v w : Row) (l : ℤ) : Row →ₗ[ℤ] ℤ where
  toFun := C u v w l
  map_add' := by intro x y; simp only [C,D,D0,gamma,dot_add_right,dot_add_left]; ring
  map_smul' := by
    intro r x
    simp only [C,D,D0,gamma,dot_smul_right,dot_smul_left,smul_eq_mul,RingHom.id_apply]
    ring

def Emap (u v : Row) (l : ℤ) : Row →ₗ[ℤ] ℤ where
  toFun := E u v l
  map_add' := by intro x y; simp only [E,alpha,dot_add_left]; ring
  map_smul' := by
    intro r x
    simp only [E,alpha,dot_smul_left,smul_eq_mul,RingHom.id_apply]
    ring

theorem D_rad {u v : Row} (ha : dot u u ≠ 0) (hd : delta u v ≠ 0)
    (x : Row) (h : ∀ y, D u v x y = 0) :
    ∃ a b d : ℤ, d ≠ 0 ∧ d • x = a • u + b • v := by
  refine ⟨alpha u v x, gamma u v x, delta u v, hd, sub_eq_zero.mp ?_⟩
  apply dot_nondegenerate
  intro y
  have hm : ∀ z w : Row, dot (z-w) y = dot z y - dot w y := by
    intro z w
    rw [eq_sub_iff_add_eq,← dot_add_left,sub_add_cancel]
  rw [hm,dot_add_left,dot_smul_left,dot_smul_left,dot_smul_left,← sub_sub]
  exact (mul_eq_zero.mp (h y)).resolve_left (pow_ne_zero 2 ha)

def frame (u v w : Row) (l m : ℤ) (ha : dot u u ≠ 0) (hd : delta u v ≠ 0)
    (hl : l ≠ 0) : Frame where
  u := u
  v := v
  C := Cmap u v w l
  D := Dmap u v
  E := Emap u v l
  k := target u v w l m
  f := offset u v m
  Du := D_first u v
  Dv := D_second u v
  symm := D_symmetric u v
  rad := D_rad ha hd
  Cu := by
    change C u v w l u = 0
    rw [C, D_symmetric, D_first,gamma]
    ring
  Cv := by
    change C u v w l v ≠ 0
    rw [C, D_symmetric, D_second, zero_sub, neg_ne_zero]
    refine mul_ne_zero hl ?_
    rwa [gamma,dot_comm v u,←sq]
  Eu := by
    change E u v l u ≠ 0
    have he : alpha u v u = delta u v := by unfold alpha delta; ring
    rw [E,he]
    exact mul_ne_zero (mul_ne_zero (by decide) hl) hd

end TwoMarked.Incidence.Gram.Schur

