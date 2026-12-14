import ECPeriodSum
import ECPeriodKernel
import ECValueLift

noncomputable section
namespace PrimeTwists.ShaProof
open Elliptic.Specialize Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

/-- Three different nonzero points killed by two. -/
structure Three {A : Type} [AddCommGroup A] (T : Fin 3 → A) : Prop where
  inj : Function.Injective T
  nz : ∀ i, T i ≠ 0
  two : ∀ i, (2:ℕ) • T i = 0

theorem Three.map {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {T : Fin 3 → A} (h : Three T) (f : A →+ B)
    (hf : ∀ R, (2:ℕ) • R = 0 → f R = 0 → R = 0) :
    Three (fun i => f (T i)) := by
  refine ⟨?_, fun i hi => h.nz i (hf _ (h.two i) hi), fun i => ?_⟩
  · intro i j he
    apply h.inj
    apply sub_eq_zero.mp
    exact hf _ (by rw [nsmul_sub, h.two, h.two, sub_self])
      (by rw [map_sub, sub_eq_zero]; exact he)
  rw [← map_nsmul, h.two, map_zero]

theorem exists_three (E : ShortCurve) : ∃ T : Fin 3 → Tate.Points E.model, Three T := by
  let u : Fin 3 → Kummer.V 1 := ![![1,0],![0,1],![1,1]]
  have hu : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hv : ∀ i, u i ≠ 0 := by
    intro i
    fin_cases i <;> decide
  let f := Tate.tors E.model 1
  have hi : Function.Injective f := Tate.tors_faithful E.model 1
  refine ⟨fun i => f (u i), hi.comp hu, fun i h => hv i (hi (h.trans (map_zero f).symm)), ?_⟩
  intro i
  simpa only [pow_one] using (Tate.tors_kernel E.model 1 (f (u i))).mpr ⟨u i, rfl⟩

def rootDisc {F : Type} [Field F] (x : Fin 3 → F) : F :=
  16 * ((x 0 - x 1) * (x 1 - x 2) * (x 2 - x 0))^2

private theorem cubic_discriminant (x y z a b : ℂ)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : x^3 + a*x + b = 0) (hy : y^3 + a*y + b = 0)
    (hz : z^3 + a*z + b = 0) :
    16 * ((x-y)*(y-z)*(z-x))^2 = -16 * (4*a^3 + 27*b^2) := by
  have hx' : x^2 + x*y + y^2 + a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hx - hy
  have hy' : y^2 + y*z + z^2 + a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination hy - hz
  have hz' : z = -x-y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzx)
    linear_combination hy' - hx'
  have ha : a = -(x^2 + x*y + y^2) := by linear_combination hx'
  have hb : b = x*y*(x+y) := by linear_combination hx - x*hx'
  rw [ha,hb,hz']
  ring

private theorem two_root {W : WeierstrassCurve ℂ} [W.IsShortNF] [W.IsElliptic]
    (P : W.toAffine.Point) (hn : P ≠ 0) (ht : (2:ℕ) • P = 0) :
    P.xCoord^3 + W.a₄*P.xCoord + W.a₆ = 0 := by
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at ht
  have hy := Point.yCoord_neg hn
  rw [ht] at hy
  simp only [Affine.negY, WeierstrassCurve.toAffine, a₁_of_isShortNF, a₃_of_isShortNF,
    zero_mul, sub_zero] at hy
  have hy' : P.yCoord = 0 := by linear_combination hy / 2
  have h := (Affine.equation_iff _ _).mp (Point.nonsingular_coords hn).1
  simpa [WeierstrassCurve.toAffine, hy'] using h.symm

/-- The discriminant from three distinct roots of the short cubic. -/
theorem three_disc {W : WeierstrassCurve ℂ} [W.IsShortNF] [W.IsElliptic]
    {T : Fin 3 → W.toAffine.Point} (h : Three T) :
    rootDisc (fun i => (T i).xCoord) = W.Δ := by
  have hd {i j : Fin 3} (hij : i ≠ j) : (T i).xCoord ≠ (T j).xCoord := by
    intro he
    have hn := h.two j
    rw [two_nsmul, ← neg_eq_iff_add_eq_zero] at hn
    exact hij (h.inj ((Point.eq_or_eq_neg_of_xCoord_eq (h.nz i) (h.nz j) he).elim id
      (fun h => h.trans hn)))
  have hc (i : Fin 3) := two_root (T i) (h.nz i) (h.two i)
  rw [W.Δ_of_isShortNF]
  exact cubic_discriminant _ _ _ _ _ (hd (by decide)) (hd (by decide)) (hd (by decide))
    (hc 0) (hc 1) (hc 2)

#print axioms exists_three
#print axioms three_disc
end PrimeTwists.ShaProof
