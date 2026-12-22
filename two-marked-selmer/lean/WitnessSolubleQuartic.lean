import WitnessSolubleField
import QuarticTensor

/-! Specialize the affine smooth point criterion to the ordinary binary quartic
discriminant and to an ordinary double point placed at infinity. -/

noncomputable section
open Polynomial
namespace TwoMarked.Witness.Soluble
open QuarticGap hiding eval

variable {K : Type} [Field K]

def chart {R : Type} [CommRing R] (f : Q R) : R[X] :=
  C f.a*X^4+C f.b*X^3+C f.c*X^2+C f.d*X+C f.e

theorem chart_eval {R : Type} [CommRing R] (f : Q R) (x : R) :
    (chart f).eval x = QuarticGap.eval f x 1 := by simp [chart,QuarticGap.eval]

lemma chart_degree (f : Q K) : (chart f).natDegree ≤ 4 := by
  unfold chart
  compute_degree

lemma chart_constant {f : Q K} (h : (chart f).degree = 0) :
    f.a = 0 ∧ f.b = 0 ∧ f.c = 0 := by
  have hn : (chart f).natDegree = 0 := by rw [natDegree,h]; rfl
  have hz (n : ℕ) (ht : 0 < n) := coeff_eq_zero_of_natDegree_lt (p := chart f)
    (show (chart f).natDegree < n from hn.trans_lt ht)
  have h₄ := hz 4 (by decide)
  have h₃ := hz 3 (by decide)
  have h₂ := hz 2 (by decide)
  simpa [chart,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] using And.intro h₄ (And.intro h₃ h₂)

lemma chart_root {L : Type} [Field L] [Algebra K L] {f : Q K} {x : L}
    (h : aeval x (chart f) = 0) :
    let g := f.map (algebraMap K L)
    g.a*x^4 + g.b*x^3 + g.c*x^2 + g.d*x + g.e = 0 := by
  simpa [chart,Q.map] using h

lemma chart_deriv {L : Type} [Field L] [Algebra K L] {f : Q K} {x : L}
    (h : aeval x (derivative (chart f)) = 0) :
    let g := f.map (algebraMap K L)
    4*g.a*x^3 + 3*g.b*x^2 + 2*g.c*x + g.d = 0 := by
  simp [chart,map_ofNat] at h
  dsimp [Q.map]
  linear_combination h

set_option maxHeartbeats 1000000 in
lemma disc_zero {f : Q K} {x : K}
    (h : f.a*x^4 + f.b*x^3 + f.c*x^2 + f.d*x + f.e = 0)
    (h' : 4*f.a*x^3 + 3*f.b*x^2 + 2*f.c*x + f.d = 0) :
    disc f = 0 := by
  have hd : f.d = -(4*f.a*x^3+3*f.b*x^2+2*f.c*x) := by linear_combination h'
  have he : f.e = 3*f.a*x^4+2*f.b*x^3+f.c*x^2 := by linear_combination h-x*h'
  unfold disc
  rw [hd,he]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem good_field (hp : 17 ≤ p) {f : Q (ZMod p)} (h : disc f ≠ 0) :
    SmoothValue (chart f) := by
  have hd : (chart f).degree ≠ 0 := by
    intro hz
    obtain ⟨ha,hb,_⟩ := chart_constant hz
    exact h (by simp [disc,ha,hb])
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) _ hd
  refine smooth_of_simple_root hp (chart_degree f) hx ?_
  intro h'
  have hz := disc_zero (f := f.map (algebraMap _ (AlgebraicClosure (ZMod p))))
    (x := x) (chart_root hx) (chart_deriv h')
  rw [← map_disc] at hz
  exact h ((map_eq_zero_iff _ (algebraMap _ _).injective).mp hz)

theorem nodal_field (hp : 17 ≤ p) {f : Q (ZMod p)}
    (ha : f.a = 0) (hb : f.b = 0) (hc : f.c ≠ 0) (hd : f.d^2-4*f.c*f.e ≠ 0) :
    SmoothValue (chart f) := by
  have hn : (chart f).degree ≠ 0 := fun e => hc (chart_constant e).2.2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod p)) _ hn
  refine smooth_of_simple_root hp (chart_degree f) hx ?_
  intro h'
  have he := chart_root hx
  have hv := chart_deriv h'
  simp [Q.map,ha,hb] at he hv
  let φ := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  apply hd
  apply φ.injective
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_zero]
  linear_combination (2*φ f.c*x+φ f.d)*hv - 4*φ f.c*he

#print axioms good_field
#print axioms nodal_field
end TwoMarked.Witness.Soluble
