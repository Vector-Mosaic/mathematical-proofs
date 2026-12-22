import IncidenceShiftRows

/-! # Fixed bounded changes suffice to find an invertible first block. -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section
namespace Shift
variable {p : ℕ} [Fact p.Prime]

def coord (x y z : Pt p) : Row (ZMod p) := ![det z y / det x y, det x z / det x y]

theorem coord_line {x y : Pt p} (h : x ≠ y) (z : Pt p) (i : Fin 2) :
    (line z i : ZMod p) = coord x y z 0 * line x i + coord x y z 1 * line y i := by
  have hn := mt (det_eq_zero _ _).mp h
  simp only [coord,Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp
  fin_cases i <;> simp [det] <;> ring

theorem coord_vol {x y z w : Pt p} (h : x ≠ y) (h' : z ≠ w) :
    vol (coord x y z) (coord x y w) ≠ 0 := by
  have hn := mt (det_eq_zero _ _).mp h
  have hm := mt (det_eq_zero _ _).mp h'
  have he : vol (coord x y z) (coord x y w) = det z w / det x y := by
    simp [vol,coord]
    field_simp
    unfold det
    ring
  rw [he]
  exact div_ne_zero hm hn

theorem coord_eval (B : Tensor) (t : Flag p) (i : Fin 4) {x y : Pt p}
    (h : x ≠ y) (z : Pt p) :
    value B (update t i z) =
    coord x y z 0 * value B (update t i x) + coord x y z 1 * value B (update t i y) := by
  rw [standard _ _ z,standard _ _ x,standard _ _ y,coord_line h z 0,coord_line h z 1]
  ring

theorem eval_cell (B : Tensor) (t : Flag p) {i j : Fin 4} (hij : i ≠ j)
    {x y : Flag p} (ho : ∀ a, x a ≠ y a) (a b : Pt p) :
    let s := coord (x i) (y i) a
    let u := coord (x j) (y j) b
    cell B i j t a b =
      s 0 * (u 0 * cell B i j t (x i) (x j) + u 1 * cell B i j t (x i) (y j)) +
      s 1 * (u 0 * cell B i j t (y i) (x j) + u 1 * cell B i j t (y i) (y j)) := by
  have h (v : Pt p) : cell B i j t v b =
      coord (x j) (y j) b 0 * cell B i j t v (x j) +
      coord (x j) (y j) b 1 * cell B i j t v (y j) := by
    unfold cell
    simp only [Function.update_comm hij.symm]
    exact coord_eval B _ _ (ho j) _
  have h' : cell B i j t a b =
      coord (x i) (y i) a 0 * cell B i j t (x i) b +
      coord (x i) (y i) a 1 * cell B i j t (y i) b :=
    coord_eval B _ _ (ho i) _
  rw [h',h,h]

theorem coord_sum (x y z : Pt p) (i : Fin 2) :
    coord x y z i = (line z 0 : ZMod p) * coord x y (sample p 0) i +
      (line z 1 : ZMod p) * coord x y (sample p 1) i := by
  fin_cases i <;> simp [coord,det,sample,line] <;> ring

theorem coord_x {x y : Pt p} (h : x ≠ y) : coord x y x = ![1,0] := by
  simp [coord,(det_eq_zero _ _).mpr rfl]; exact mt (det_eq_zero x y).mp h

theorem coord_y {x y : Pt p} (h : x ≠ y) : coord x y y = ![0,1] := by
  simp [coord,(det_eq_zero _ _).mpr rfl]; exact mt (det_eq_zero x y).mp h

theorem coord_two (x y : Pt p) (i : Fin 2) :
    coord x y (sample p 2) i = coord x y (sample p 0) i + coord x y (sample p 1) i := by
  simpa [sample,line] using coord_sum x y (sample p 2) i

theorem quad_identity {K : Type} [Field K] (e f a b c d s t : K)
    (x y : Row K) :
    let z := s • x + t • y
    Q e f a b c d z z =
      (s^2-s*t)*Q e f a b c d x x + (t^2-s*t)*Q e f a b c d y y +
      s*t*Q e f a b c d (x+y) (x+y) := by
  simp [Q]
  ring

def norms (e f a b c d : ZMod p) (x y : Row (ZMod p)) :=
  Q e f a b c d (tensor x y) (tensor x y)

theorem norm_interpolate (e f a b c d : ZMod p) (t : Row (ZMod p)) (x y z : Pt p)
    (h : ∀ n, norms e f a b c d (coord x y (sample p n)) t = 0) :
    norms e f a b c d (coord x y z) t = 0 := by
  let u := fun n => tensor (coord x y (sample p n)) t
  have hh : tensor (coord x y z) t = (line z 0:ZMod p) • u 0 + (line z 1:ZMod p) • u 1 := by
    funext j
    fin_cases j <;> simp [u,tensor] <;> rw [coord_sum _ _ z] <;> ring
  have he : u 0 + u 1 = u 2 := by
    funext j
    fin_cases j <;> simp [u,tensor,coord_two] <;> ring
  rw [norms,hh,quad_identity,he]
  change ∀ n, Q e f a b c d (u n) (u n) = 0 at h
  simp [h]

theorem norm_interpolate' (e f a b c d : ZMod p) (t : Row (ZMod p)) (x y z : Pt p)
    (h : ∀ n, norms e f a b c d t (coord x y (sample p n)) = 0) :
    norms e f a b c d t (coord x y z) = 0 := by
  let u := fun n => tensor t (coord x y (sample p n))
  have hh : tensor t (coord x y z) = (line z 0:ZMod p) • u 0 + (line z 1:ZMod p) • u 1 := by
    funext j
    fin_cases j <;> simp [u,tensor] <;> rw [coord_sum _ _ z] <;> ring
  have he : u 0 + u 1 = u 2 := by
    funext j
    fin_cases j <;> simp [u,tensor,coord_two] <;> ring
  rw [norms,hh,quad_identity,he]
  change ∀ n, Q e f a b c d (u n) (u n) = 0 at h
  simp [h]

end Shift
end
end TwoMarked.Incidence.Chart
