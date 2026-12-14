import ECCharts
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Descent

/-!
# Regular functions on marked complex Weierstrass curves

A function has a single quotient of integral polynomials in the seven
coordinates of the pair, with a denominator nonzero on the entire
exact-order locus. Cleared identities keep track of the denominators.
-/

noncomputable section
namespace PrimeTwists.Congruent
open Elliptic.Specialize WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

abbrev Fn := ∀ W : WeierstrassCurve ℂ, W.toAffine.Point → ℂ

private def ev (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) : Poly →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (tuple W T)

def Regular (n : ℕ) (f : Fn) : Prop :=
  ∃ a b : Poly, ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → ev W T b ≠ 0 ∧ f W T * ev W T b = ev W T a

variable {n : ℕ} {f g : Fn}

theorem Regular.add (hf : Regular n f) (hg : Regular n g) :
    Regular n (fun W T => f W T + g W T) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a*d + c*b, b*d, ?_⟩
  intro W _ T ht
  obtain ⟨hb,ha⟩ := h W T ht
  obtain ⟨hd,hc⟩ := h' W T ht
  rw [map_mul, map_add, map_mul, map_mul, ← ha, ← hc]
  exact ⟨mul_ne_zero hb hd, by ring⟩

theorem Regular.sub (hf : Regular n f) (hg : Regular n g) :
    Regular n (fun W T => f W T - g W T) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a*d - c*b, b*d, ?_⟩
  intro W _ T ht
  obtain ⟨hb,ha⟩ := h W T ht
  obtain ⟨hd,hc⟩ := h' W T ht
  rw [map_mul, map_sub, map_mul, map_mul, ← ha, ← hc]
  exact ⟨mul_ne_zero hb hd, by ring⟩

theorem Regular.mul (hf : Regular n f) (hg : Regular n g) :
    Regular n (fun W T => f W T * g W T) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a*c, b*d, ?_⟩
  intro W _ T ht
  obtain ⟨hb,ha⟩ := h W T ht
  obtain ⟨hd,hc⟩ := h' W T ht
  rw [map_mul, map_mul, ← ha, ← hc]
  exact ⟨mul_ne_zero hb hd, by ring⟩

theorem Regular.div (hf : Regular n f) (hg : Regular n g)
    (hne : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      addOrderOf T = n → g W T ≠ 0) :
    Regular n (fun W T => f W T / g W T) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a*d, b*c, ?_⟩
  intro W _ T ht
  obtain ⟨hb,ha⟩ := h W T ht
  obtain ⟨hd,hc⟩ := h' W T ht
  have hg' := hne W T ht
  rw [map_mul, map_mul, ← ha, ← hc]
  refine ⟨mul_ne_zero hb (mul_ne_zero hg' hd), ?_⟩
  calc
    _ = (f W T / g W T * g W T) * (ev W T b * ev W T d) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hg', mul_assoc]

theorem regular_nat (n k : ℕ) : Regular n (fun _ _ => (k : ℂ)) := by
  refine ⟨k, 1, ?_⟩
  intro W _ T _
  rw [map_one, map_natCast, mul_one]
  exact ⟨one_ne_zero, rfl⟩

private def X : Fin 7 → Poly := MvPolynomial.X
private def U : WeierstrassCurve Poly := ⟨X 0, X 1, X 2, X 3, X 4⟩

private theorem ev_X (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) (i : Fin 7) :
    ev W T (X i) = tuple W T i :=
  MvPolynomial.eval₂_X _ _ _

private theorem ev_curve (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) :
    U.map (ev W T) = W := by
  ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, U, ev_X] <;> rfl

/-- For a multiple away from the identity, the squared division polynomial
is a denominator nonvanishing on the entire exact-order locus. -/
theorem regular_x (n k : ℕ) (hk : ¬ n ∣ k) :
    Regular n (fun _ T => (k • T).xCoord) := by
  refine ⟨(U.Φ k).eval (X 5), (U.ΨSq k).eval (X 5), ?_⟩
  intro W _ T ht
  have hn : k • T ≠ 0 := fun h => hk (ht ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  have ht' : T ≠ 0 := fun h => hn (by rw [h, nsmul_zero])
  have h := Point.nonsingular_coords ht'
  have h' := Point.nonsingular_coords hn
  rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, ← map_ΨSq,
      ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, ← map_Φ, ev_curve, ev_X]
  constructor
  · change (W.ΨSq k).eval T.xCoord ≠ 0
    rw [ne_eq, W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h, zsmul_fromAffine_eq_zero_iff,
      Point.some_coords ht']
    exact hn
  · exact W.mul_eval_ΨSq_eq_eval_Φ_of_zsmul h h' (n := k) (by
      rw [natCast_zsmul, Point.some_coords ht', Point.some_coords hn])

theorem regular_charts {B : ShortCurve}
    (P : ∀ W : WeierstrassCurve ℂ, W.toAffine.Point → (B.model⁄ℂ).toAffine.Point)
    (hP : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      addOrderOf T = n → P W T ≠ 0)
    (hx : Regular n (fun W T => (P W T).xCoord))
    (hy : Regular n (fun W T => (P W T).yCoord)) :
    ∃ S : Set Chart, Covers S n ℂ ∧
      ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
        addOrderOf T = n → Shows S W T (P W T) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨c,d,h'⟩ := hy
  let chart : Chart := ![a*d, c*b, b*d]
  refine ⟨{chart}, ?_, ?_⟩
  · intro W _ T ht
    refine ⟨chart, rfl, fun he => ?_⟩
    have he' : ev W T (b*d) = 0 := congrFun he 2
    rw [map_mul] at he'
    exact mul_ne_zero (h W T ht).1 (h' W T ht).1 he'
  · intro W _ T ht q hq _
    obtain rfl : q = chart := hq
    obtain ⟨hb,ha⟩ := h W T ht
    obtain ⟨hd,hc⟩ := h' W T ht
    rw [Represents.of_ne_zero (hP W T ht)]
    change ev W T (a*d) = (P W T).xCoord * ev W T (b*d) ∧
      ev W T (c*b) = (P W T).yCoord * ev W T (b*d) ∧ ev W T (b*d) ≠ 0
    rw [map_mul, map_mul, map_mul, ← ha, ← hc]
    exact ⟨by ring, by ring, mul_ne_zero hb hd⟩

#print axioms Regular.add
#print axioms Regular.sub
#print axioms Regular.mul
#print axioms Regular.div
#print axioms regular_nat
#print axioms regular_x
#print axioms regular_charts

end PrimeTwists.Congruent
