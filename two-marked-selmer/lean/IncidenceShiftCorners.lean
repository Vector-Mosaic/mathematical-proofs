import IncidenceShiftBasis

/-! # The four adapted entries of an actual block -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section
namespace Shift
variable {p : ℕ} [Fact p.Prime] {x y : Flag p} {B : Tensor}

theorem cells (B : Tensor) (x y : Flag p) (i j : Fin 4) {S : Finset (Fin 4)}
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    cell B i j (mix x y S) (x i) (x j) = value B (mix x y (insert i (insert j S))) ∧
    cell B i j (mix x y S) (x i) (y j) = value B (mix x y (insert i S)) ∧
    cell B i j (mix x y S) (y i) (x j) = value B (mix x y (insert j S)) ∧
    cell B i j (mix x y S) (y i) (y j) = value B (mix x y S) := by
  have h (a) (ha : a ∉ S) : update (mix x y S) a (y a) = mix x y S := by
    convert update_eq_self a (mix x y S) using 2
    simp [mix,ha]
  simp only [cell,h i hi,h j hj,mix_insert]
  rw [Function.update_comm hij.symm,h i hi]
  simp

theorem bil_mix {i j k l : Fin 4} (hd : distinct i j k l)
    (B : Tensor) (n m : Fin 3) (t : Flag p) {a b : Flag p}
    (hk : t k = a k) (hl : t l = b l) :
    Pencil.bil (row B j k l n m) (vec a k) (vec b l) =
      cell B i j t (sample p n) (sample p m) := by
  rw [row_eval hd]
  simp only [vec,lift_line,hk,hl]

theorem corners (hx : B ∈ A x) (hy : B ∈ A y) (ho : ∀ r, x r ≠ y r)
    {i j k l : Fin 4} (hd : distinct i j k l) (n m : Fin 3) :
    let s := coord (x i) (y i) (sample p n)
    let t := coord (x j) (y j) (sample p m)
    let M := row B j k l n m
    Pencil.bil M (vec x k) (vec x l) = edge B x y k l*s 1*t 1 ∧
    Pencil.bil M (vec x k) (vec y l) = edge B x y i k*s 0*t 1+edge B x y j k*s 1*t 0 ∧
    Pencil.bil M (vec y k) (vec x l) = edge B x y i l*s 0*t 1+edge B x y j l*s 1*t 0 ∧
    Pencil.bil M (vec y k) (vec y l) = edge B x y i j*s 0*t 0 := by
  have hq := mixed_four hx y hd
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  have hD : distinct i j k l := ⟨hij,hik,hil,hjk,hjl,hkl⟩
  have e (u v) : value B (mix x y {u,v}) = edge B x y u v := by rw [edge,pair_comm]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have h := cells B x y i j (S:={k,l}) (by simp [hik,hil]) (by simp [hjk,hjl]) hij
    rw [bil_mix hD B n m (mix x y {k,l}) (by simp [mix]) (by simp [mix]),
      eval_cell _ _ hij ho,h.1,h.2.1,h.2.2.1,h.2.2.2,hq,
      mixed_three hx y hik hil hkl,mixed_three hx y hjk hjl hkl,e]
    ring
  · have h := cells B x y i j (S:={k}) (by simp [hik]) (by simp [hjk]) hij
    rw [bil_mix hD B n m (mix x y {k}) (by simp [mix]) (by simp [mix,hkl.symm]),
      eval_cell _ _ hij ho,h.1,h.2.1,h.2.2.1,h.2.2.2,
      mixed_three hx y hij hik hjk,mixed_single hy,e,e]
    ring
  · have h := cells B x y i j (S:={l}) (by simp [hil]) (by simp [hjl]) hij
    rw [bil_mix hD B n m (mix x y {l}) (by simp [mix,hkl]) (by simp [mix]),
      eval_cell _ _ hij ho,h.1,h.2.1,h.2.2.1,h.2.2.2,
      mixed_three hx y hij hil hjl,mixed_single hy,e,e]
    ring
  · have h := cells B x y i j (S:=∅) (by simp) (by simp) hij
    rw [bil_mix hD B n m (mix x y ∅) (by simp [mix]) (by simp [mix]),
      eval_cell _ _ hij ho,h.1,h.2.1,h.2.2.1,h.2.2.2]
    simp only [insert_empty_eq,mix_empty,(vanishes hy).1,mixed_single hy,e]
    ring

theorem metric (hx : B ∈ A x) (hy : B ∈ A y) (ho : ∀ r, x r ≠ y r)
    {i j k l : Fin 4} (hd : distinct i j k l) (n m r s : Fin 3) :
    vol (vec x k) (vec y k) * vol (vec x l) (vec y l) *
      (Pencil.inner (row B j k l n m) (row B j k l r s) : ZMod p) =
    polar (edge B x y i j) (edge B x y k l) (edge B x y i k)
      (edge B x y i l) (edge B x y j k) (edge B x y j l)
      (coord (x i) (y i) (sample p n)) (coord (x j) (y j) (sample p m))
      (coord (x i) (y i) (sample p r)) (coord (x j) (y j) (sample p s)) := by
  obtain ⟨a,b,c,d⟩ := corners hx hy ho hd n m
  obtain ⟨a',b',c',d'⟩ := corners hx hy ho hd r s
  rw [transformed,a,b,c,d,a',b',c',d']
  rfl

theorem find_block (hx : B ∈ A x) (hy : B ∈ A y) (ho : ∀ r, x r ≠ y r)
    {i j k l : Fin 4} (hd : distinct i j k l) (h₂ : (2:ZMod p) ≠ 0)
    (hA : edge B x y i k * edge B x y i l ≠ 0) :
    ∃ n m : Fin 3, (Pencil.inner (row B j k l n m) (row B j k l n m) : ZMod p) ≠ 0 := by
  by_contra! h
  have he := fun n m => metric hx hy ho hd n m n m
  have h₀ (s : Row (ZMod p)) : vol s s = 0 := by unfold vol; ring
  simp only [h,mul_zero,split_polar,h₀,zero_add] at he
  have h₁ := norm_interpolate (edge B x y i j) (edge B x y k l)
    (edge B x y i k) (edge B x y i l) (edge B x y j k) (edge B x y j l)
    (coord (x j) (y j) (y j)) (x i) (y i) (x i)
    (fun n => norm_interpolate' _ _ _ _ _ _ _ _ _ _ (fun m => (he n m).symm))
  rw [coord_x (ho i),coord_y (ho j)] at h₁
  apply mul_ne_zero h₂ hA
  simpa [norms,Q,tensor,mul_assoc] using h₁

def reduced (p : ℕ) [Fact p.Prime] (q : Quad) : Prop :=
  let u := q.1
  let v := q.2.1
  let w := q.2.2.1
  let z := q.2.2.2
  let f := fun M N => (Pencil.inner M N : ZMod p)
  relation (f u u) (f u v) (f u w) (f v w) (f v v) (f w w)
    (f v z) (f w z) (f u z) (f z z)

theorem find_rows (hx : B ∈ A x) (hy : B ∈ A y) (ho : ∀ r, x r ≠ y r)
    {i j k l : Fin 4} (hd : distinct i j k l) (h₂ : (2:ZMod p) ≠ 0)
    (he : edge B x y i j * edge B x y k l ≠ 0)
    (hA : edge B x y i k * edge B x y i l ≠ 0)
    (hG : 4*edge B x y i k*edge B x y i l*edge B x y j k*edge B x y j l =
      (edge B x y i j * edge B x y k l -
       edge B x y i k * edge B x y j l - edge B x y i l * edge B x y j k)^2) :
    ∃ n m : Fin 3, reduced p (rows B j k l n m) := by
  obtain ⟨n,m,h⟩ := find_block hx hy ho hd h₂ hA
  have h₁ := coord_vol (ho i) (sample_ne (p:=p) n)
  have h₂' := coord_vol (ho j) (sample_ne (p:=p) m)
  have h' := metric hx hy ho hd
  refine ⟨n,m,?_⟩
  exact weighted (mul_ne_zero (independent (ho k)) (independent (ho l))) he hG h₁ h₂'
    h (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _)
      (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _) (h' _ _ _ _)

end Shift
end
end TwoMarked.Incidence.Chart
