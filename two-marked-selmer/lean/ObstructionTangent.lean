import ObstructionNormalize
import OrbitKernel

/-! # Removing the scalar from the raw transporter -/

noncomputable section
open TwoMarked.Orbit (Mat transform factor B0 CQ weier curve)
open WeierstrassCurve.Affine
namespace TwoMarked.Obstruction.Transport
variable {K : Type} [Field K]

def shift (u D T : K) : Orbit.Small K := !![1,u;-T,D-u*T]

def shrink (d : K) : Fin 4 → Orbit.Small K := ![d • (1 : Orbit.Small K),1,1,1]

theorem shrink_factor (d : K) : factor (shrink d) = d^2 := by
  simp [factor,shrink]
theorem shrink_transform (d : K) (A : Mat K) : transform (shrink d) A = d • A := by
  change Orbit.pair (d • (1 : Orbit.Small K)) 1 * A * (Orbit.pair 1 1).transpose = _
  have he : Orbit.pair (d • (1 : Orbit.Small K)) 1 = d • (1 : Mat K) := by
    simpa using Orbit.pair_smul d 1 (1 : Orbit.Small K) 1
  rw [he,Orbit.pair_one,Matrix.transpose_one,mul_one,Matrix.smul_mul,one_mul]

theorem transform_smul (g : Fin 4 → Orbit.Small K) (A : Mat K) (d : K) :
    transform g (d • A) = d • transform g A := by
  unfold transform
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem raw {u A a b r s B T L k x y : K}
    (hb : B = A+a*u+b) (ht : T = L+a)
    (hp : (u-r)*(u-s)*(u-(-r-s)) = A*B)
    (hs : (u-r)*(u-s)+(u-r)*(u-(-r-s))+(u-s)*(u-(-r-s)) = A*T+B*L)
    (hk : k = 3*u-L*T) (hx : x = u-k) (hy : y = T*k-B)
    (ha : A ≠ 0) (hb' : B ≠ 0) (hd : A+B ≠ 0) :
    ∃ (W : Fin 4 → Orbit.Small K), factor W = -y ∧
      transform W (B0 a b r s) = CQ a r s x y ∧
      ∃ d : K, d ≠ 0 ∧ W 0 = d • shift u (A+B) T := by
  let R := u-r
  let S := u-s
  let H := u-(-r-s)
  have h₀ : R*S*H ≠ 0 := hp.trans_ne (mul_ne_zero ha hb')
  have hr := left_ne_zero_of_mul (left_ne_zero_of_mul h₀)
  have hs' := right_ne_zero_of_mul (left_ne_zero_of_mul h₀)
  have hh := right_ne_zero_of_mul h₀
  have hk' : k = R+S+H-L*T := by unfold R S H; rw [hk]; ring
  let m := (A+B)^2*B
  have hm : m ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) hb'
  let Z' := diagonals (Z B T R) (Z B T S) (Z B T H)
  let W := Z' * unscaled A B R S H T * translate u
  refine ⟨shrink m⁻¹ * W,?_,?_,m⁻¹,inv_ne_zero hm,?_⟩
  · have hw : factor W = m^2*(-y) := raw_factor hp hs hk' hy hb' hr hs' hh u
    rw [Orbit.factor_mul,shrink_factor,hw,← mul_assoc,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hm),one_mul]
  · have h₁ : transform (translate u) (B0 a b r s) = centered A B R S H T L := by
      rw [hb,ht]; exact to_center _ _ _ _ _ _ _
    have hm' : transform (unscaled A B R S H T) (centered A B R S H T L)
        = (A+B)^2 • middle A B R S H T L := to_middle hp hs
    have h₂ : transform Z' (middle A B R S H T L) = B • target R S H T L k y :=
      to_target hp hs hk' hy hb' hr hs' hh
    have ht' : target R S H T L k y = CQ a r s x y := by
      unfold R S H target CQ
      rw [ht,hx]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    unfold W
    rw [Orbit.transform_mul,shrink_transform,Orbit.transform_mul,Orbit.transform_mul,h₁,hm',
      transform_smul,h₂,ht',smul_smul,smul_smul,mul_assoc,show m⁻¹ *((A+B)^2*B) = 1 from inv_mul_cancel₀ hm,
      one_smul]
  · change (m⁻¹ • (1 : Orbit.Small K)) *
      (1 * !![1,0;-T,A+B] * !![1,u;0,1]) = _
    rw [Matrix.smul_mul,one_mul,one_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shift, Matrix.mul_apply,Fin.sum_univ_two]
    ring

def tangent (a b r s u A : K) : K :=
  (3*u^2-r^2-r*s-s^2-a*A)/(2*A+a*u+b)

theorem tangent_equations [DecidableEq K] {a b r s u A x y : K}
    {h : (weier a b r s).toAffine.Nonsingular u A}
    {p : (weier a b r s).toAffine.Nonsingular x y}
    (hq : Point.some u A h + Point.some u A h = Point.some x y p) :
    let L := tangent a b r s u A
    2*A+a*u+b ≠ 0 ∧ x = L^2+a*L-u-u ∧ y = (L+a)*(u-x) - (A+a*u+b) := by
  have hn : A ≠ (weier a b r s).toAffine.negY u A := by
    intro e
    rw [Point.add_self_of_Y_eq e] at hq
    cases hq
  have hd : 2*A+a*u+b ≠ 0 := by
    intro he
    apply hn
    dsimp [negY,weier,WeierstrassCurve.toAffine]
    linear_combination he
  have hL : (weier a b r s).toAffine.slope u u A A = tangent a b r s u A := by
    rw [slope_of_Y_ne rfl hn]
    dsimp [tangent,negY,weier,WeierstrassCurve.toAffine]
    congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hn,Point.some.injEq] at hq
  obtain ⟨hx,hy⟩ := hq
  rw [hL] at hx hy
  refine ⟨hd,?_,?_⟩
  · rw [← hx]; dsimp [addX,weier,WeierstrassCurve.toAffine]; ring
  · rw [← hx,← hy]
    dsimp [addY,negAddY,negY,addX,weier,WeierstrassCurve.toAffine]
    ring


theorem raw_point [DecidableEq K] {a b r s u A x y : K}
    {h : (weier a b r s).toAffine.Nonsingular u A}
    {p : (weier a b r s).toAffine.Nonsingular x y}
    (hq : Point.some u A h + Point.some u A h = Point.some x y p)
    (ha : A ≠ 0) (hb : A+a*u+b ≠ 0) :
    ∃ W : Fin 4 → Orbit.Small K, factor W = -y ∧
      transform W (B0 a b r s) = CQ a r s x y ∧
      ∃ d : K, d ≠ 0 ∧ W 0 = d • shift u (2*A+a*u+b) (tangent a b r s u A+a) := by
  obtain ⟨hd,hx,hy⟩ := tangent_equations hq
  let L := tangent a b r s u A
  have hp := (Orbit.equation_iff_curve a b r s u A).mp h.1
  unfold curve at hp
  have he : L * (2*A+a*u+b) = 3*u^2-r^2-r*s-s^2-a*A := div_mul_cancel₀ _ hd
  have hs : (u-r)*(u-s)+(u-r)*(u-(-r-s))+(u-s)*(u-(-r-s)) =
      A*(L+a)+(A+a*u+b)*L := by linear_combination -he
  have he' : A+(A+a*u+b) = 2*A+a*u+b := by ring
  rw [← he']
  apply raw rfl rfl _ hs (k:=u-x) _ (by ring) hy ha hb (he'.trans_ne hd)
  · linear_combination -hp
  · change u-x = 3*u - tangent a b r s u A * (tangent a b r s u A+a)
    linear_combination -hx

end TwoMarked.Obstruction.Transport

#print axioms TwoMarked.Obstruction.Transport.raw_point
