import Mathlib

/-! An elementary smooth point test for double covers in degree at most four.
If there is no smooth affine point, Euler's criterion and two differentiations
force the polynomial to divide the fifth power of its derivative. -/

noncomputable section
open Polynomial
namespace TwoMarked.Witness.Soluble

variable {p : ℕ} [hprime : Fact p.Prime]

def SmoothValue (f : (ZMod p)[X]) : Prop :=
  ∃ x y : ZMod p, y^2 = f.eval x ∧ (y ≠ 0 ∨ (derivative f).eval x ≠ 0)

lemma vanish (g : (ZMod p)[X]) (h : ∀ t, g.eval t = 0) : X^p-X ∣ g := by
  let H : (ZMod p)[X] := X^p-X
  have hd : H.natDegree = p := natDegree_X_pow_sub_X hprime.out.one_lt
  apply EuclideanDomain.mod_eq_zero.mp
  apply (g % H).eq_zero_of_natDegree_lt_card_of_eval_eq_zero Function.injective_id
  · intro t
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    simp only [H,id_eq,eval_sub,eval_mul,eval_pow,eval_X,ZMod.pow_card,sub_self,zero_mul,h]
  · rw [ZMod.card]
    refine lt_of_lt_of_eq ?_ hd
    exact natDegree_mod_lt g (by rw [hd]; exact hprime.out.ne_zero)

lemma p_half (hp : 17 ≤ p) : 2*(p/2)+1=p := by
  obtain ⟨k,hk⟩ := hprime.out.odd_of_ne_two (by omega)
  omega

lemma euler_vanishing (hp : 17 ≤ p) {f : (ZMod p)[X]} (h : ¬ SmoothValue f) :
    X^p-X ∣ derivative f * (f^(p/2)+1) := by
  apply vanish
  intro t
  rw [eval_mul,eval_add,eval_pow,eval_one]
  by_cases ht : f.eval t = 0
  · have hz : (derivative f).eval t = 0 := by
      by_contra hn
      exact h ⟨t,0,by rw [ht]; simp,Or.inr hn⟩
    rw [hz,zero_mul]
  have hn : ¬ IsSquare (f.eval t) := by
    rintro ⟨y,hy⟩
    exact h ⟨t,y,(sq y).trans hy.symm,Or.inl (fun e => ht (by simp [hy,e]))⟩
  have he : (f.eval t ^ (p/2))^2 = 1 := by
    rw [← pow_mul,show p/2*2 = p-1 by have := p_half hp; omega]
    exact ZMod.pow_card_sub_one_eq_one ht
  have he' := (sq_eq_one_iff.mp he).resolve_left (mt (ZMod.euler_criterion p ht).mpr hn)
  rw [he',neg_add_cancel,mul_zero]

lemma euler_derivative (hp : 17 ≤ p) (f : (ZMod p)[X]) :
    2*f*derivative (f^(p/2)) = -derivative f * f^(p/2) := by
  have h : 2*C ((p/2 : ℕ) : ZMod p) = (-1 : (ZMod p)[X]) := by
    have he : (2 : ZMod p)*((p/2 : ℕ) : ZMod p)+1 = 0 := by
      exact_mod_cast (show (((2*(p/2)+1 : ℕ) : ZMod p)) = 0 by
        rw [p_half hp,ZMod.natCast_self])
    rw [← C_ofNat,← C_mul,eq_neg_iff_add_eq_zero,← C_1,← C_add,he,C_0]
  have hpow : f*f^(p/2-1) = f^(p/2) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [derivative_pow]
  linear_combination (f*f^(p/2-1)*derivative f)*h - derivative f * hpow

section Differential
variable {K : Type} [Field K] {f R H F G S : K[X]}

lemma first_step (hH : derivative H = -1)
    (e₀ : R*(F+1) = H*G) (hF : 2*f*derivative F = -R*F) :
    ∃ S : K[X], S = 2*f*R*derivative G - (2*f*derivative R-R^2)*G ∧
      H*S = 2*f*R*G+R^3 := by
  obtain he := congrArg derivative e₀
  rw [derivative_mul,derivative_add,derivative_one,derivative_mul,hH] at he
  refine ⟨_,rfl,?_⟩
  linear_combination -(2*f*R)*he + (2*f*derivative R-R^2)*e₀ + R^2*hF

lemma second_step (hH : derivative H = -1) (hf : derivative f = R)
    (hS : S = 2*f*R*derivative G - (2*f*derivative R-R^2)*G)
    (e₁ : H*S = 2*f*R*G+R^3) :
    H ∣ R^5 - 2*f*R^3*derivative R - 4*f*R*S := by
  have he := congrArg derivative e₁
  simp only [derivative_mul,derivative_add,derivative_pow,derivative_ofNat,hH,hf] at he
  norm_num at he
  rw [C_ofNat] at he
  have he' : H*derivative S = 2*S + (R^2+4*f*derivative R)*G + 3*R^2*derivative R := by
    linear_combination he - hS
  refine ⟨(R^2+4*f*derivative R)*S - 2*f*R*derivative S,?_⟩
  linear_combination 2*f*R*he' - (R^2+4*f*derivative R)*e₁

lemma small_G (hp : 17 ≤ p) (hd : f.natDegree ≤ 4) (hr : R.natDegree ≤ 3)
    (hdH : H.natDegree = p) (e₀ : R*(f^(p/2)+1) = H*G) :
    G.natDegree ≤ p+1 := by
  by_cases hg : G = 0
  · simp [hg]
  have hn : H ≠ 0 := fun h => by rw [h,natDegree_zero] at hdH; omega
  have hb : (H*G).natDegree ≤ 3 + 4*(p/2) := by
    rw [← e₀]
    apply (natDegree_mul_le ..).trans
    refine Nat.add_le_add hr ((natDegree_add_le ..).trans ?_)
    rw [natDegree_pow,natDegree_one]
    exact max_le ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)) (Nat.zero_le _)
  rw [natDegree_mul hn hg,hdH] at hb
  have := p_half hp
  omega

omit hprime in
lemma small_S (hp : 17 ≤ p) (hd : f.natDegree ≤ 4) (hr : R.natDegree ≤ 3)
    (hdH : H.natDegree = p) (hg : G.natDegree ≤ p+1)
    (e₁ : H*S = 2*f*R*G+R^3) : S.natDegree ≤ 8 := by
  by_cases hs : S = 0
  · simp [hs]
  have hn : H ≠ 0 := fun h => by rw [h,natDegree_zero] at hdH; omega
  have hb : (H*S).natDegree ≤ p+8 := by
    rw [e₁]
    compute_degree
    omega
  rw [natDegree_mul hn hs,hdH] at hb
  omega

lemma small_result (hd : f.natDegree ≤ 4) (hr : R.natDegree ≤ 3)
    (hs : S.natDegree ≤ 8) :
    (R^5 - 2*f*R^3*derivative R - 4*f*R*S).natDegree ≤ 15 := by
  have := natDegree_derivative_le R
  compute_degree
  omega

end Differential

theorem nonsoluble_dvd (hp : 17 ≤ p) {f : (ZMod p)[X]} (hd : f.natDegree ≤ 4)
    (h : ¬ SmoothValue f) : f ∣ (derivative f)^5 := by
  let H : (ZMod p)[X] := X^p-X
  let R := derivative f
  have hdH : H.natDegree = p := natDegree_X_pow_sub_X hprime.out.one_lt
  have hH : derivative H = -1 := by
    rw [show H=X^p-X by rfl,derivative_sub,derivative_pow,derivative_X,ZMod.natCast_self]
    simp
  have hr : R.natDegree ≤ 3 := (natDegree_derivative_le f).trans (by omega)
  obtain ⟨G,hG⟩ := euler_vanishing hp h
  obtain ⟨S,hS,he⟩ := first_step hH hG (euler_derivative hp f)
  have hg := small_G hp hd hr hdH hG
  have hs := small_S hp hd hr hdH hg he
  have hx := second_step hH rfl hS he
  have hn : R^5 - 2*f*R^3*derivative R - 4*f*R*S = 0 := by
    by_contra hn
    have hb := (natDegree_le_of_dvd hx hn).trans (small_result hd hr hs)
    rw [hdH] at hb
    omega
  refine ⟨2*R^3*derivative R+4*R*S,?_⟩
  change R^5 = _
  linear_combination hn

theorem smooth_of_simple_root (hp : 17 ≤ p) {f : (ZMod p)[X]} (hd : f.natDegree ≤ 4)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x : K}
    (hx : aeval x f = 0) (hs : aeval x (derivative f) ≠ 0) : SmoothValue f := by
  by_contra h
  obtain ⟨g,hg⟩ := nonsoluble_dvd hp hd h
  apply pow_ne_zero 5 hs
  rw [← map_pow,hg,map_mul,hx,zero_mul]

#print axioms smooth_of_simple_root
end TwoMarked.Witness.Soluble
