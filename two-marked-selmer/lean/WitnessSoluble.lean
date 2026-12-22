import WitnessSolubleNode
import QuarticGap
import LocalLiftSoluble

/-! Local solubility at a good prime or after moving an ordinary double point
to infinity modulo p, in the coefficient and tensor interfaces. -/

noncomputable section
namespace TwoMarked.Witness.Soluble
open QuarticGap
variable {p : ℕ} [Fact p.Prime]

lemma coe_lift (f : Q ℚ_[p]) (h : Integral f) :
    (lift f h).map (algebraMap ℤ_[p] ℚ_[p]) = f := rfl

lemma disc_lift (f : Q ℚ_[p]) (h : Integral f) :
    ‖disc (lift f h)‖ = ‖disc f‖ := by
  rw [← PadicInt.norm_coe]
  change ‖algebraMap ℤ_[p] ℚ_[p] (disc (lift f h))‖ = _
  rw [map_disc,coe_lift]

lemma coe_value {f : Q ℚ_[p]} (h : Integral f)
    (he : ∃ x y : ℤ_[p], y^2 = eval (lift f h) x 1) :
    ∃ t : ℚ_[p], IsSquare (eval f t 1) := by
  obtain ⟨x,y,he'⟩ := he
  refine ⟨x,y,?_⟩
  have e := congrArg (algebraMap ℤ_[p] ℚ_[p]) he'.symm
  simp only [eval,map_mul,map_pow,map_add,map_one] at e
  rw [← sq]
  exact e

theorem good_padic (hp : 17 ≤ p) {f : Q ℚ_[p]} (h : Integral f) (hd : ‖disc f‖ = 1) :
    ∃ t : ℚ_[p], IsSquare (eval f t 1) :=
  coe_value h (good hp ((disc_lift f h).trans hd))

theorem nodal_padic (hp : 17 ≤ p) {f : Q ℚ_[p]} (h : Integral f)
    (ha : ‖f.a‖ < 1) (hb : ‖f.b‖ < 1) (hc : ‖f.c‖ = 1) (hd : ‖f.d^2-4*f.c*f.e‖ = 1) :
    ∃ t : ℚ_[p], IsSquare (eval f t 1) := by
  apply coe_value h
  refine nodal hp ha hb hc ?_
  rw [← PadicInt.norm_coe]
  push_cast
  exact hd

theorem good_tensor (hp : 17 ≤ p) {B : Orbit.Mat ℚ_[p]}
    (h : Integral (firstQuartic B)) (hd : ‖disc (firstQuartic B)‖ = 1) :
    LocalLift.Soluble B := by
  obtain ⟨t,ht⟩ := good_padic hp h hd
  exact ⟨t,1,Or.inr one_ne_zero,ht⟩

/-- A node in arbitrary projective position specified by its residual factorization. -/
theorem any_node_tensor (hp : 17 ≤ p) {B : Orbit.Mat ℚ_[p]}
    (h : Integral (firstQuartic B))
    (hn : OneNode ((lift (firstQuartic B) h).map PadicInt.toZMod)) : LocalLift.Soluble B := by
  obtain ⟨t,ht⟩ := coe_value h (lift_node hp hn)
  exact ⟨t,1,Or.inr one_ne_zero,ht⟩

/-- Alternate input when the coordinates placing the node at infinity are supplied. -/
theorem nodal_tensor (hp : 17 ≤ p) {B : Orbit.Mat ℚ_[p]} {m : Orbit.Small ℚ_[p]}
    {f : Q ℚ_[p]} (hm : m.det ≠ 0) (he : Transforms m (firstQuartic B) f) (h : Integral f)
    (ha : ‖f.a‖ < 1) (hb : ‖f.b‖ < 1) (hc : ‖f.c‖ = 1) (hd : ‖f.d^2-4*f.c*f.e‖ = 1) :
    LocalLift.Soluble B := by
  obtain ⟨t,ht⟩ := nodal_padic hp h ha hb hc hd
  refine ⟨m 0 0*t+m 1 0*1,m 0 1*t+m 1 1*1,?_,?_⟩
  · by_contra! hz
    apply hm
    rw [Matrix.det_fin_two]
    linear_combination m 0 0 * hz.2 - m 0 1 * hz.1
  · rw [he t 1]
    exact (show IsSquare (m.det^2) from ⟨m.det,sq _⟩).mul ht

#print axioms good_tensor
#print axioms any_node_tensor
#print axioms nodal_tensor
end TwoMarked.Witness.Soluble
