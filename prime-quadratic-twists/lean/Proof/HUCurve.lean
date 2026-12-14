import HUBase
import PrimeTwists.Silverman

/-!
# Elliptic curves under evaluation of coefficient sequences

A sequence of Weierstrass equations is one equation over the product ring.
Its specializations at the coordinate projections and at `L.e` compute the
discriminant and the j-invariant. To lift an elliptic equation, modify a
coefficientwise lift only where its discriminant vanishes.
-/

noncomputable section
namespace PrimeTwists.Hecke.Eval
open Filter
open scoped Classical WeierstrassCurve

theorem ne_zero (L : Eval) (a : ℕ → Tate.K) :
    L.e a ≠ 0 ↔ ∀ᶠ i in Ω, a i ≠ 0 := by
  rw [Ne, L.vanishes]
  exact (show (¬ ∀ᶠ i in Ω, a i = 0) ↔ ∃ᶠ i in Ω, a i ≠ 0 by
    simp only [Filter.Frequently, ne_eq, not_not]).trans Ultrafilter.frequently_iff_eventually

theorem rat (L : Eval) (q : ℚ) : L.e (fun _ => (q : Tate.K)) = (q : ℂ) :=
  map_ratCast (L.e.comp (Pi.constRingHom ℕ Tate.K)) q

theorem rat_map (L : Eval) (q : ℚ) :
    L.e (fun _ => algebraMap ℚ Tate.K q) = algebraMap ℚ ℂ q :=
  DFunLike.congr_fun (RingHom.ext_rat (L.e.comp
    ((Pi.constRingHom ℕ Tate.K).comp (algebraMap ℚ Tate.K))) (algebraMap ℚ ℂ)) q

theorem curve_base (L : Eval) (B : ShortCurve) :
    L.curve (fun _ => B.model⁄Tate.K) = B.model⁄ℂ := by
  apply WeierstrassCurve.ext <;> exact L.rat_map _

theorem curve_congr (L : Eval) {W V : ℕ → WeierstrassCurve Tate.K}
    (h : ∀ᶠ i in Ω, W i = V i) : L.curve W = L.curve V := by
  apply WeierstrassCurve.ext <;> simp only [curve, L.eq] <;>
    filter_upwards [h] with i hi <;> rw [hi]

private def family (W : ℕ → WeierstrassCurve Tate.K) : WeierstrassCurve (ℕ → Tate.K) :=
  ⟨fun i => (W i).a₁, fun i => (W i).a₂, fun i => (W i).a₃,
    fun i => (W i).a₄, fun i => (W i).a₆⟩

private theorem family_Δ (W : ℕ → WeierstrassCurve Tate.K) :
    (family W).Δ = fun i => (W i).Δ := by
  funext i
  exact ((family W).map_Δ (Pi.evalRingHom (fun _ : ℕ => Tate.K) i)).symm

theorem curve_Δ (L : Eval) (W : ℕ → WeierstrassCurve Tate.K) :
    (L.curve W).Δ = L.e (fun i => (W i).Δ) :=
  ((family W).map_Δ L.e).trans (congrArg L.e (family_Δ W))

private theorem family_elliptic (W : ℕ → WeierstrassCurve Tate.K)
    [∀ i, (W i).IsElliptic] : (family W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, family_Δ, Pi.isUnit_iff]
  exact fun i => (W i).isUnit_Δ

theorem curve_elliptic (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    [∀ i, (W i).IsElliptic] : (L.curve W).IsElliptic := by
  let _ := family_elliptic W
  change ((family W).map L.e).IsElliptic
  infer_instance

theorem curve_j (L : Eval) (W : ℕ → WeierstrassCurve Tate.K)
    [∀ i, (W i).IsElliptic] [(L.curve W).IsElliptic] :
    (L.curve W).j = L.e (fun i => (W i).j) := by
  let _ := family_elliptic W
  have hj : (family W).j = fun i => (W i).j := by
    funext i
    exact ((family W).map_j (Pi.evalRingHom (fun _ : ℕ => Tate.K) i)).symm
  exact ((family W).map_j L.e).trans (congrArg L.e hj)

theorem curve_lift (L : Eval) (V : WeierstrassCurve ℂ) [V.IsElliptic] :
    ∃ W : ℕ → WeierstrassCurve Tate.K, (∀ i, (W i).IsElliptic) ∧ L.curve W = V := by
  obtain ⟨a₁, h₁⟩ := L.onto V.a₁
  obtain ⟨a₂, h₂⟩ := L.onto V.a₂
  obtain ⟨a₃, h₃⟩ := L.onto V.a₃
  obtain ⟨a₄, h₄⟩ := L.onto V.a₄
  obtain ⟨a₆, h₆⟩ := L.onto V.a₆
  let U (i : ℕ) : WeierstrassCurve Tate.K := ⟨a₁ i, a₂ i, a₃ i, a₄ i, a₆ i⟩
  have hu : L.curve U = V := WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆
  have hgood : ∀ᶠ i in Ω, (U i).Δ ≠ 0 := by
    rw [← L.ne_zero, ← L.curve_Δ, hu]
    exact V.isUnit_Δ.ne_zero
  obtain ⟨i₀, hi₀⟩ := hgood.exists
  let W (i : ℕ) := if (U i).Δ = 0 then U i₀ else U i
  refine ⟨W, ?_, (L.curve_congr (V := U) ?_).trans hu⟩
  · intro i
    unfold W
    split
    · exact ⟨isUnit_iff_ne_zero.mpr hi₀⟩
    · exact ⟨isUnit_iff_ne_zero.mpr (by assumption)⟩
  · filter_upwards [hgood] with i hi
    exact ite_eq_right hi

#print axioms ne_zero
#print axioms rat
#print axioms rat_map
#print axioms curve_base
#print axioms curve_congr
#print axioms curve_Δ
#print axioms curve_elliptic
#print axioms curve_j
#print axioms curve_lift

end PrimeTwists.Hecke.Eval
