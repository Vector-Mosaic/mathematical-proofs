import ObstructionSlot
import ObstructionConic

/-!
# Finding a singular rational element of the twist

Construct a conic x² = a y² + b z² inside the twisted algebra. At a
split place it has a point for the elementary reason that a linear
combination of I, X and Y can kill a prescribed column.
-/

noncomputable section
open TwoMarked.Selmer
namespace TwoMarked.Obstruction

section Plane
variable {F : Type} [Field F]

def plane (X Y : M₂ F) (x y z : F) : M₂ F :=
  x • (1 : M₂ F) + y • X + z • Y

theorem det_plane {X Y : M₂ F} (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXY : (X*Y).trace = 0) (x y z : F) :
    (plane X Y x y z).det = x^2 + X.det*y^2 + Y.det*z^2 := by
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at hX hY hXY
  simp [plane,Matrix.det_fin_two,Matrix.smul_apply]
  linear_combination (x*y+z*y*(Y 0 0+Y 1 1))*hX + x*z*hY - y*z*hXY

theorem plane_zero {X Y : M₂ F} [CharZero F] (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXY : (X*Y).trace = 0) (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    {x y z : F} (h : plane X Y x y z = 0) : x=0 ∧ y=0 ∧ z=0 := by
  have hdet (t u v : F) :
      (t+x)^2 + X.det*(u+y)^2 + Y.det*(v+z)^2 =
      t^2 + X.det*u^2 + Y.det*v^2 := by
    rw [← det_plane hX hY hXY,← det_plane hX hY hXY]
    have he : plane X Y (t+x) (u+y) (v+z) = plane X Y t u v + plane X Y x y z := by
      simp only [plane,add_smul]
      abel
    rw [he,h,add_zero]
  refine ⟨?_,?_,?_⟩
  · linear_combination (hdet 1 0 0 - hdet 0 0 0)/2
  · apply (mul_eq_zero.mp ?_).resolve_left hx
    linear_combination (hdet 0 1 0 - hdet 0 0 0)/2
  · apply (mul_eq_zero.mp ?_).resolve_left hy
    linear_combination (hdet 0 0 1 - hdet 0 0 0)/2

theorem concrete_soluble (X Y : M₂ F) (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXY : (X*Y).trace = 0) : Soluble (-X.det) (-Y.det) := by
  have hv : ∃ y z : F, y * X 1 0 + z * Y 1 0 = 0 ∧ (y ≠ 0 ∨ z ≠ 0) := by
    by_cases he : X 1 0 = 0
    · exact ⟨1,0,by simp [he], by simp⟩
    exact ⟨Y 1 0, -X 1 0, by ring, Or.inr (neg_ne_zero.mpr he)⟩
  obtain ⟨y,z,he,hn⟩ := hv
  let x := -(y*X 0 0 + z*Y 0 0)
  refine ⟨x,y,z,?_,Or.inr hn⟩
  have ht : (plane X Y x y z).det = 0 := by
    have h₀ : plane X Y x y z 0 0 = 0 := by
      simp [plane,x,Matrix.smul_apply]
    have h₁ : plane X Y x y z 1 0 = 0 := by
      simpa [plane,Matrix.one_apply,Matrix.smul_apply] using he
    rw [Matrix.det_fin_two,h₀,h₁]; ring
  rw [det_plane hX hY hXY] at ht
  linear_combination ht

end Plane

namespace Slot
variable {s : Slot} {X Y : M₂ K}

theorem Fixed.plane (hX : s.Fixed X) (hY : s.Fixed Y) (x y z : ℚ) :
    s.Fixed (Obstruction.plane X Y (x : K) (y : K) (z : K)) :=
  ((fixed_one.smul x).add (hX.smul y)).add (hY.smul z)

/-- A nonzero (0,1) coefficient rules out a scalar matrix. A commutator
with this matrix is automatically orthogonal to it for the trace form. -/
theorem generators (s : Slot) :
    ∃ X Y : M₂ K, s.Fixed X ∧ s.Fixed Y ∧ X ≠ 0 ∧ Y ≠ 0 ∧
      X.trace = 0 ∧ Y.trace = 0 ∧ (X*Y).trace = 0 := by
  let f : M₂ K →ₗ[K] K :=
    { toFun := fun X => X 0 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨A,hA,h₀⟩ := s.exists_fixed f !![0,1;0,0] (show (1:K) ≠ 0 from one_ne_zero)
  obtain ⟨t,ht⟩ := hA.trace
  let X := A - ((↑(t/2 : ℚ) : K) • (1 : M₂ K))
  have hX : s.Fixed X := hA.sub (fixed_one.smul (t/2))
  have hx : X 0 1 ≠ 0 := by simpa [X,Matrix.one_apply] using (show A 0 1 ≠ 0 from h₀)
  let g : M₂ K →ₗ[K] K :=
    { toFun := fun M => (X*M-M*X) 0 1
      map_add' := by
        intro M N
        simp only [mul_add,add_mul,Matrix.sub_apply,Matrix.add_apply]; abel
      map_smul' := by
        intro a M
        simp [mul_sub] }
  have hg : g !![0,0;0,1] ≠ 0 := by
    simpa [g,Matrix.mul_apply,Fin.sum_univ_two] using hx
  obtain ⟨M,hM,hY⟩ := s.exists_fixed g _ hg
  refine ⟨X,X*M-M*X,hX,(hX.mul hM).sub (hM.mul hX),?_,?_,?_,?_,?_⟩
  · exact fun e => hx (by rw [e]; rfl)
  · exact fun e => hY (show (X*M-M*X) 0 1 = 0 from by rw [e]; rfl)
  · simp [X,Matrix.trace_fin_two,ht]
  · rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]
  · rw [mul_sub,Matrix.trace_sub,← mul_assoc,Matrix.trace_mul_comm X,
      Matrix.trace_mul_cycle,sub_self]

end Slot
end TwoMarked.Obstruction
