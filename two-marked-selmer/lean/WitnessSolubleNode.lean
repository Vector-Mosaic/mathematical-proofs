import WitnessSolubleLift

/-! The ordinary node can be at any rational point of the projective line.
A quadratic residual factor of degree one in this chart is allowed,
so that one simple root can be at infinity. -/

noncomputable section
open Polynomial
namespace TwoMarked.Witness.Soluble
open QuarticGap hiding eval

variable {p : ℕ} [Fact p.Prime]

/-- Factorization in the chart (x,1), including either possibility for the node. -/
def OneNode (f : Q (ZMod p)) : Prop :=
  (f.a = 0 ∧ f.b = 0 ∧ f.c ≠ 0 ∧ f.d^2-4*f.c*f.e ≠ 0) ∨
  ∃ t a b c : ZMod p, chart f = (X-C t)^2 * (C a*X^2 + C b*X + C c) ∧
    a*t^2+b*t+c ≠ 0 ∧ b^2-4*a*c ≠ 0

theorem smooth_node (hp : 17 ≤ p) {f : Q (ZMod p)} (h : OneNode f) :
    SmoothValue (chart f) := by
  rcases h with ⟨ha,hb,hc,hd⟩ | ⟨t,a,b,c,hf,ht,hd⟩
  · exact nodal_field hp ha hb hc hd
  let g := C a*X^2+C b*X+C c
  have hn : g.degree ≠ 0 := by
    intro he
    have h0 : g.natDegree = 0 := by rw [natDegree,he]; rfl
    have ha : a = 0 := by
      simpa [g,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] using
        coeff_eq_zero_of_natDegree_lt (p := g) (n := 2) (by omega)
    have hb : b = 0 := by
      simpa [g,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] using
        coeff_eq_zero_of_natDegree_lt (p := g) (n := 1) (by omega)
    exact hd (by simp [ha,hb])
  let L := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) L
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero L _ hn
  have hxe : φ a*x^2+φ b*x+φ c = 0 := by simpa [g,φ] using hx
  have hxt : x-φ t ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hxe
    apply ht
    apply φ.injective
    simpa only [map_add,map_mul,map_pow,map_zero] using hxe
  have hs : aeval x (derivative g) ≠ 0 := by
    intro he
    have h' : 2*φ a*x+φ b = 0 := by
      simp [g] at he
      unfold φ
      linear_combination he
    apply hd
    apply φ.injective
    simp only [map_sub,map_pow,map_mul,map_ofNat,map_zero]
    linear_combination (2*φ a*x+φ b)*h' - 4*φ a*hxe
  have hfac : chart f = (X-C t)^2 * g := hf
  apply smooth_of_simple_root hp (chart_degree f) (x := x)
  · rw [hfac,map_mul,hx,mul_zero]
  · rw [hfac,derivative_mul,map_add,map_mul,hx,mul_zero,zero_add,map_mul,map_pow,
      map_sub,aeval_X,aeval_C]
    exact mul_ne_zero (pow_ne_zero _ hxt) hs

theorem lift_node (hp : 17 ≤ p) {f : Q ℤ_[p]}
    (h : OneNode (f.map PadicInt.toZMod)) : ∃ x y : ℤ_[p], y^2 = QuarticGap.eval f x 1 :=
  lift_chart hp (smooth_node hp h)

#print axioms lift_node
end TwoMarked.Witness.Soluble
