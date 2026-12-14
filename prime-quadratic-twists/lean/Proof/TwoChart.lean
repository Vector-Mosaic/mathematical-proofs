import MarkRegular
import TwoTower

/-!
# A single chart for both level-32 coordinates

The three ratios use the same four differences of abscissas after
transport to the top level. Their nonvanishing forces every input
that occurs in a denominator to stay away from zero.
-/

noncomputable section
namespace PrimeTwists.Congruent
open scoped Classical WeierstrassCurve

private def Nonvanishing (f : Fn) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = 32 → f W T ≠ 0

private theorem input_ne {r x : ℂ} (h : nextGap r x ≠ 0) : x ≠ 0 :=
  (div_ne_zero_iff.mp h).2

private theorem ratio_ne {r x : ℂ} (h : ratio r x ≠ 0) : r ≠ 0 ∧ x ≠ 0 :=
  ⟨(div_ne_zero_iff.mp h).2, input_ne (div_ne_zero_iff.mp h).1⟩

variable {r x y : Fn}

private theorem reg_next (hr : Regular 32 r) (hx : Regular 32 x)
    (hn : Nonvanishing (fun W T => nextGap (r W T) (x W T))) :
    Regular 32 (fun W T => nextGap (r W T) (x W T)) := by
  simp only [nextGap, sq]
  exact ((hx.sub hr).mul (hx.sub hr)).div hx (fun W _ T h => input_ne (hn W T h))

private theorem reg_ratio (hr : Regular 32 r) (hx : Regular 32 x)
    (hn : Nonvanishing (fun W T => ratio (r W T) (x W T))) :
    Regular 32 (fun W T => ratio (r W T) (x W T)) :=
  (reg_next hr hx (fun W _ T h => (div_ne_zero_iff.mp (hn W T h)).1)).div hr
    (fun W _ T h => (ratio_ne (hn W T h)).1)

private theorem reg_later (hr : Regular 32 r) (hx : Regular 32 x) (hy : Regular 32 y)
    (hn : Nonvanishing (fun W T => later (r W T) (x W T) (y W T))) :
    Regular 32 (fun W T => later (r W T) (x W T) (y W T)) :=
  reg_ratio (reg_next hr hx (fun W _ T h => (ratio_ne (hn W T h)).1))
    (reg_next hr hy (fun W _ T h => (ratio_ne (hn W T h)).2)) hn

private def d (k : ℕ) : Fn := fun W T => gap W T k 16

private theorem reg_d (k : ℕ) (hk : ¬32 ∣ k) : Regular 32 (d k) :=
  (regular_x 32 k hk).sub (regular_x 32 16 (by decide))

private theorem common8 (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) :
    t8 W (4 • T) = ratio (d 8 W T) (d 4 W T) := by
  simp only [d, t8, gap, ← mul_smul]
  rfl

private theorem common16 (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) :
    t16 W (2 • T) = later (d 8 W T) (d 4 W T) (d 2 W T) := by
  simp only [d, t16, gap, ← mul_smul]
  rfl

theorem regular32
    (h : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      addOrderOf T = 32 → Tower (t8 W (4 • T)) (t16 W (2 • T)) (t32 W T)) :
    Regular 32 x32 ∧ Regular 32 y32 := by
  have hr := reg_d 8 (by decide)
  have hx := reg_d 4 (by decide)
  have hy := reg_d 2 (by decide)
  have hz := reg_d 1 (by decide)
  have hu : Nonvanishing (fun W T => ratio (d 8 W T) (d 4 W T)) := by
    intro W _ T ht
    dsimp only
    rw [← common8]
    exact (h W T ht).first
  have hv : Nonvanishing (fun W T => later (d 8 W T) (d 4 W T) (d 2 W T)) := by
    intro W _ T ht
    dsimp only
    rw [← common16]
    exact (h W T ht).middle
  have ru : Regular 32 (fun W T => t8 W (4 • T)) := by
    simp only [common8]
    exact reg_ratio hr hx hu
  have rv : Regular 32 (fun W T => t16 W (2 • T)) := by
    simp only [common16]
    exact reg_later hr hx hy hv
  have rw' : Regular 32 t32 :=
    reg_later (reg_next hr hx (fun W _ T ht => (ratio_ne (hv W T ht)).1))
      (reg_next hr hy (fun W _ T ht => (ratio_ne (hv W T ht)).2))
      (reg_next hr hz (fun W _ T ht => input_ne (ratio_ne (h W T ht).last).2))
      (fun W _ T ht => (h W T ht).last)
  have four : Regular 32 (fun _ _ => (4 : ℂ)) := by
    simpa only [Nat.cast_ofNat] using regular_nat 32 4
  have eight : Regular 32 (fun _ _ => (8 : ℂ)) := by
    simpa only [Nat.cast_ofNat] using regular_nat 32 8
  constructor
  · exact rv.div four (by intros; norm_num)
  · refine (((rv.add four).mul rv).mul (ru.sub four)).div
      (((eight.mul rw').mul (ru.add four))) ?_
    intro W _ T ht
    have H := h W T ht
    have hn : t8 W (4 • T) + 4 ≠ 0 := by
      intro he
      have hz' := H.left
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz'
      exact mul_ne_zero H.first (pow_ne_zero 2 H.middle) hz'
    exact mul_ne_zero (mul_ne_zero (by norm_num) H.last) hn

#print axioms regular32
end PrimeTwists.Congruent
