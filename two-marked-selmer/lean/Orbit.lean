import OrbitAction
import OrbitSection

noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [Field K] [CharZero K]

theorem label_normalized (g : Fin 4 → Small K) (a b r s x y : K)
    (h : curve a b r s x y) (hs : factor g * (-y) = 1) :
    label (transform g (CQ a r s x y)) = (a,b,r,s) := by
  rw [label_transform, label_CQ a b r s x y h]
  have scale (c d : K) (A : Data K) : dilate c (dilate d A) = dilate (c*d) A := by
    simp [dilate, mul_pow, mul_assoc]
  rw [scale, hs]
  simp [dilate]

end TwoMarked.Orbit
