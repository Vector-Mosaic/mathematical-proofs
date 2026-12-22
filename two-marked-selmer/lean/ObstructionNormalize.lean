import ObstructionTransport

/-! # The normalization and determinant of the point section -/

noncomputable section
open TwoMarked.Orbit (Mat transform factor B0 CQ)
namespace TwoMarked.Obstruction.Transport
variable {K : Type} [Field K]

def Z (B T R : K) := T-B/R

theorem scaled_entries {A B R S H T L k : K} (hp : R*S*H = A*B)
    (hs : R*S+R*H+S*H = A*T+B*L) (hk : k = R+S+H-L*T)
    (hr : R ≠ 0) :
    S*H-A*T = -A*Z B T R ∧ (S*H-B*L)*Z B T R = B*(k-R) := by
  subst k
  unfold Z
  constructor
  · field_simp
    linear_combination hp
  · field_simp
    linear_combination T*hp - B*hs

theorem scaled_product {A B R S H T L k y : K} (hp : R*S*H = A*B)
    (hs : R*S+R*H+S*H = A*T+B*L) (hk : k = R+S+H-L*T)
    (hy : y = T*k-B) (hb : B ≠ 0) (hr : R ≠ 0) (hs' : S ≠ 0) (hh : H ≠ 0) :
    A*Z B T R*Z B T S*Z B T H = B*y := by
  subst y k
  apply mul_left_cancel₀ hb
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_comm B A,← hp]
  unfold Z
  field_simp
  linear_combination T^3*hp - T^2*B*hs

def diagonals (p q w : K) : Fin 4 → Orbit.Small K :=
  ![1,!![p,0;0,1],!![q,0;0,1],!![w,0;0,1]]

def target (R S H T L k y : K) : Mat K :=
  !![y,0,0,0;0,0,0,1;0,-y,-y,k-R;-y,k-S,k-H,-(T-L)]

theorem to_target {A B R S H T L k y : K} (hp : R*S*H = A*B)
    (hs : R*S+R*H+S*H = A*T+B*L) (hk : k = R+S+H-L*T)
    (hy : y = T*k-B) (hb : B ≠ 0) (hr : R ≠ 0) (hs' : S ≠ 0) (hh : H ≠ 0) :
    transform (diagonals (Z B T R) (Z B T S) (Z B T H)) (middle A B R S H T L) =
      B • target R S H T L k y := by
  have h := scaled_product hp hs hk hy hb hr hs' hh
  obtain ⟨h₁,h₁'⟩ := scaled_entries hp hs hk hr
  obtain ⟨h₂,h₂'⟩ := scaled_entries (R:=S) (S:=R) (H:=H) (by rw [mul_comm S R,hp])
    (T:=T) (L:=L) (k:=k) (A:=A) (B:=B) (by linear_combination hs) (by linear_combination hk) hs'
  obtain ⟨h₃,h₃'⟩ := scaled_entries (R:=H) (S:=R) (H:=S) (by linear_combination hp)
    (T:=T) (L:=L) (k:=k) (A:=A) (B:=B) (by linear_combination hs) (by linear_combination hk) hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonals,middle,target,transform,Orbit.pair_formula,Matrix.mul_apply,
      Fin.sum_univ_four,h₁,h₂,h₃]
  all_goals first | linear_combination h | linear_combination -h |
    linear_combination h₁' | linear_combination h₂' | linear_combination h₃' | ring

theorem raw_factor {A B R S H T L k y : K} (hp : R*S*H = A*B)
    (hs : R*S+R*H+S*H = A*T+B*L) (hk : k = R+S+H-L*T)
    (hy : y = T*k-B) (hb : B ≠ 0) (hr : R ≠ 0) (hs' : S ≠ 0) (hh : H ≠ 0)
    (u : K) :
    factor (diagonals (Z B T R) (Z B T S) (Z B T H) *
      unscaled A B R S H T * translate u) = ((A+B)^2*B)^2 * (-y) := by
  have h := scaled_product hp hs hk hy hb hr hs' hh
  rw [Orbit.factor_mul,Orbit.factor_mul]
  simp [factor,diagonals,unscaled,translate,Matrix.det_fin_two]
  linear_combination -(A+B)^4 * Z B T R * Z B T S * Z B T H * hp -
    (A+B)^4 * B * h

end TwoMarked.Obstruction.Transport
