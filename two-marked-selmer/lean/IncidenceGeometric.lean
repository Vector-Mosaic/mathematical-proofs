import Incidence

/-! Singular flags over a coefficient extension, in the same numbering
as the integer lattice. We test both contractions at each slot. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset
open scoped Classical
abbrev Row (K : Type) := Fin 2 → K
abbrev Frame (K : Type) := Fin 4 → Row K
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]

def unit (j : Fin 2) : Row K := fun k => if k = j then 1 else 0
def wedge (x y : Row K) := x 0 * y 1 - x 1 * y 0
def Adapted (v w : Frame K) := ∀ i, wedge (v i) (w i) ≠ 0
def Same (v y : Frame K) := ∀ i, wedge (v i) (y i) = 0
def Normal (v w : Frame K) := ∀ i,
    (v i 0 = 1 ∧ w i = ![0,1]) ∨ (v i = ![0,1] ∧ w i = ![1,0])

def value (B : Fin 16 → R) (v : Frame K) : K :=
  ∑ a : Fin 4 → Fin 2, algebraMap R K (B (Flags.index a)) * ∏ i, v i (a i)

def Singular (B : Fin 16 → R) (v : Frame K) : Prop :=
  (∀ i, v i ≠ 0) ∧ ∀ i j, value B (Function.update v i (unit j)) = 0

def Unique (B : Fin 16 → R) (v : Frame K) :=
  ∀ y : Frame K, Singular B y → Same v y

def select (v w : Frame K) (I : Finset (Fin 4)) : Frame K :=
  fun i => if i ∈ I then w i else v i

def coeff (B : Fin 16 → R) (v w : Frame K) (I : Finset (Fin 4)) := value B (select v w I)
def M (B : Fin 16 → R) (v w : Frame K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => if i = j then 0 else coeff B v w ({i,j} : Finset (Fin 4))ᶜ

def n (B : Fin 16 → R) (v w : Frame K) (i : Fin 4) := coeff B v w ({i} : Finset (Fin 4))ᶜ
def t (B : Fin 16 → R) (_v w : Frame K) := value B w
def border (B : Fin 16 → R) (v w : Frame K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => K)
    (Fin.lastCases (motive := fun _ => K) (2*t B v w) (n B v w) j)
    (fun k => Fin.lastCases (motive := fun _ => K) (n B v w k) (M B v w k) j) i

def L (B : Fin 16 → R) (v w : Frame K) := (border B v w).det
def shift (v w : Frame K) (s : Fin 4 → K) : Frame K :=
  fun i j => w i j + s i * v i j

section
variable (B : Fin 16 → R) (v w : Frame K)

@[simp] theorem border_cast_cast (i j : Fin 4) :
    border B v w i.castSucc j.castSucc = M B v w i j := by simp only [border,Matrix.of_apply,Fin.lastCases_castSucc]
@[simp] theorem border_cast_last (i : Fin 4) :
    border B v w i.castSucc (Fin.last 4) = n B v w i := by simp only [border,Matrix.of_apply,Fin.lastCases_last,Fin.lastCases_castSucc]
@[simp] theorem border_last_cast (i : Fin 4) :
    border B v w (Fin.last 4) i.castSucc = n B v w i := by simp only [border,Matrix.of_apply,Fin.lastCases_last,Fin.lastCases_castSucc]
@[simp] theorem border_last_last :
    border B v w (Fin.last 4) (Fin.last 4) = 2*t B v w := by simp only [border,Matrix.of_apply,Fin.lastCases_last]
@[simp] theorem M_diag (i : Fin 4) : M B v w i i = 0 := by simp [M]

theorem M_comm (i j : Fin 4) : M B v w i j = M B v w j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [M,Matrix.of_apply,ite_eq_right h,ite_eq_right (Ne.symm h),pair_comm i j]

@[simp] theorem M_transpose : (M B v w).transpose = M B v w := by
  ext i j
  exact M_comm B v w j i

theorem value_update (i : Fin 4) (x : Row K) :
    value B (Function.update v i x) =
      ∑ k, x k * value B (Function.update v i (unit k)) := by
  unfold value
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun a _ => ?_
  have hp (b : Row K) :
      (∏ k, Function.update v i b k (a k)) = b (a i) * ∏ k ∈ univ.erase i, v k (a k) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  simp only [hp,unit,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  simp [mul_left_comm]

@[simp] theorem coeff_empty : coeff B v w ∅ = value B v := by unfold coeff select; simp
@[simp] theorem coeff_univ : coeff B v w univ = value B w := by unfold coeff select; simp
theorem coeff_singleton (i : Fin 4) :
    coeff B v w {i} = value B (Function.update v i (w i)) := by
  unfold coeff
  congr 1
  funext j
  by_cases h : j = i <;> simp [select,h]

theorem value_scale (c : Fin 4 → K) :
    value B (fun i j => c i * v i j) = (∏ i, c i) * value B v := by
  simp only [value,Finset.prod_mul_distrib,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end
variable {B : Fin 16 → R} {v : Frame K}

theorem Singular.update (h : Singular B v) (i : Fin 4) (x : Row K) :
    value B (Function.update v i x) = 0 := by rw [value_update]; simp [h.2]

theorem Singular.value_eq_zero (h : Singular B v) : value B v = 0 := by
  simpa using h.update 0 (v 0)

theorem Singular.coeff_singleton (h : Singular B v) (w : Frame K) (i : Fin 4) :
    coeff B v w {i} = 0 := by rw [Geometric.coeff_singleton,h.update]

theorem Singular.scale [IsDomain K] (h : Singular B v) {c : Fin 4 → K} (hc : ∀ i, c i ≠ 0) :
    Singular B (fun i j => c i * v i j) := by
  constructor
  · intro i he
    apply h.1 i
    exact funext fun j => (mul_eq_zero.mp (congrFun he j)).resolve_left (hc i)
  intro i j
  have hh : Function.update (fun i j => c i * v i j) i (unit j) =
      fun k l => Function.update c i 1 k * Function.update v i (unit j) k l := by
    funext k l
    by_cases h : k = i <;> simp [h]
  rw [hh,value_scale,h.2,mul_zero]

end TwoMarked.Incidence.Geometric
