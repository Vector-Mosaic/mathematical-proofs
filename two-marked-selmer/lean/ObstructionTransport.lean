import OrbitPoint

/-!
# The tensor change of coordinates at a half-point

If U=(u,A), write B=A+au+b, D=A+B and R_i=u−r_i. For tangent
slope L at U set T=L+a. Then (x,y)=2U has x=u−k and y=T k−B,
where k=3u−LT. The three last substitutions each have a constant
second row. This file checks their simultaneous effect on the tensor.
-/

noncomputable section
open TwoMarked.Orbit (Mat transform factor B0 CQ)
namespace TwoMarked.Obstruction.Transport
variable {K : Type} [Field K]

def centered (A B R S H T L : K) : Mat K :=
  !![1,0,0,R;0,S,H,B-A;0,0,0,1;0,1,1,T-L]

def translate (u : K) : Fin 4 → Orbit.Small K := ![!![1,u;0,1],1,1,1]

theorem to_center (u a b r s A L : K) :
    transform (translate u) (B0 a b r s) =
      centered A (A+a*u+b) (u-r) (u-s) (u-(-r-s)) (L+a) L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [translate,B0,centered,transform,Orbit.pair_formula,Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

def unscaled (A B R S H T : K) : Fin 4 → Orbit.Small K :=
  ![!![1,0;-T,A+B],!![A,R;B,-R],!![A,S;B,-S],!![A,H;B,-H]]

def middle (A B R S H T L : K) : Mat K :=
  !![A,0,0,0;
     0,0,0,B;
     0,R*S-A*T,R*H-A*T,S*H-B*L;
     S*H-A*T,R*H-B*L,R*S-B*L,-B*(T-L)]

set_option maxHeartbeats 8000000 in
theorem to_middle {A B R S H T L : K}
    (hp : R*S*H = A*B) (hs : R*S+R*H+S*H = A*T+B*L) :
    transform (unscaled A B R S H T) (centered A B R S H T L) =
      (A+B)^2 • middle A B R S H T L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unscaled,centered,transform,Orbit.pair_formula,Matrix.mul_apply,
      Fin.sum_univ_four,middle]
  · linear_combination (2*A+B)*hp
  · linear_combination -A*hp
  · linear_combination -A*hp
  · linear_combination -B*hp
  · linear_combination -A*hp
  · linear_combination -B*hp
  · linear_combination -B*hp
  · linear_combination (2*B+A)*hp
  · linear_combination -T*(2*A+B)*hp + (A+B)*(A*hs + (T-L)*hp)
  · linear_combination T*A*hp + (A+B)*(-A*hs - (T-L)*hp)
  · linear_combination T*A*hp + (A+B)*(-A*hs - (T-L)*hp)
  · linear_combination T*B*hp + (A+B)*(-B*hs + (T-L)*hp)
  · linear_combination T*A*hp + (A+B)*(-A*hs - (T-L)*hp)
  · linear_combination T*B*hp + (A+B)*(-B*hs + (T-L)*hp)
  · linear_combination T*B*hp + (A+B)*(-B*hs + (T-L)*hp)
  · linear_combination -T*(2*B+A)*hp + (A+B)*(B*hs - (T-L)*hp)

end TwoMarked.Obstruction.Transport
