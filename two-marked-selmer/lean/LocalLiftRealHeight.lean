import LocalLiftRealScale
import RealCountBounded
import TransferenceHeight
import LocalLiftOrbit
import GlueInvariant
import LocalLiftRealSoluble
import ProjectionRecovery

/-! # The real representative box at the original height cutoff

The input height is twelfth-power normalized, the label is dilated by four,
and the tensor action preserves that label. Thus the scaling of a unit box
is exactly twice the square root of the twelfth root of the cutoff. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open Orbit

private lemma normalize {x u : ℝ} (hu : 0 < u) (hx : |x| ≤ u) :
    ∃ z, |z| ≤ 1 ∧ x = u*z := by
  refine ⟨x/u,?_,(mul_div_cancel₀ _ hu.ne').symm⟩
  rw [abs_div,abs_of_pos hu]
  exact (div_le_one hu).mpr hx

lemma rescale_bound {a b r s c : ℝ} (hc : 0 < c)
    (ha : |a| ≤ c^2) (hb : |b| ≤ (c^2)^3) (hr : |r| ≤ (c^2)^2) (hs : |s| ≤ (c^2)^2)
    (hd : (E a b r s).Δ ≠ 0) (P : (E a b r s).toAffine.Point) :
    ∃ A, Represents P A ∧ ∃ k : Orbit.G ℝ, ∀ i j, |(k • A) i j| ≤ 64*c := by
  obtain ⟨a',ha',rfl⟩ := normalize (by positivity) ha
  obtain ⟨b',hb',rfl⟩ := normalize (by positivity) hb
  obtain ⟨r',hr',rfl⟩ := normalize (by positivity) hr
  obtain ⟨s',hs',rfl⟩ := normalize (by positivity) hs
  have he : (E (c^2*a') ((c^2)^3*b') ((c^2)^2*r') ((c^2)^2*s')).Δ =
      (c^2)^12 * (E a' b' r' s').Δ := by
    simp only [E, WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  let : (E a' b' r' s').IsElliptic := ⟨isUnit_iff_ne_zero.mpr
    (fun h => hd (by rw [he,h,mul_zero]))⟩
  obtain ⟨B,hB,g,hg,-,hb⟩ := scaled_bound hc ha' hb' hr' hs' P
  exact ⟨B,hB,Orbit.project (⟨g,hg⟩ : Orbit.G' ℝ),hb⟩

private lemma cutoff {x : ℤ} {N m w : ℕ} (h : x.natAbs^m ≤ N)
    (hw : w*m = 12) (hm : m ≠ 0) :
    |(x:ℝ)| ≤ Flags.size N ^ w := by
  have ht : Flags.size N ^ 12 = (N : ℝ) := by
    rw [Flags.size, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hp : 0 ≤ Flags.size N := by unfold Flags.size; positivity
  apply le_of_pow_le_pow_left₀ hm (by positivity)
  rw [←pow_mul,hw,ht,← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast h

theorem of_point {x : Label} {N : ℕ} {B : Mat ℤ} (hN : 1 ≤ N) (hx : x ∈ below Set.univ N)
    (hΔ : (weier ((4:ℝ)*x.1) (4^3*x.2.1) (4^2*x.2.2.1) (4^2*x.2.2.2)).Δ ≠ 0)
    (P : (E ((4:ℝ)*x.1) (4^3*x.2.1) (4^2*x.2.2.1) (4^2*x.2.2.2)).toAffine.Point)
    (h : ∀ A, Represents P A → ∃ g : Orbit.G ℝ, g • RealCount.realMat B = A) :
    RealCount.HasBoundedRep B (128*Flags.size N^((1:ℝ)/2)) := by
  obtain ⟨-,hH,-⟩ := mem_below.mp hx
  simp only [height,max_le_iff] at hH
  have ha := cutoff (w:=1) hH.1 (by decide) (by decide)
  have hb := cutoff (w:=3) hH.2.1 (by decide) (by decide)
  have hr := cutoff (w:=2) hH.2.2.1 (by decide) (by decide)
  have hs := cutoff (w:=2) hH.2.2.2.1 (by decide) (by decide)
  have hp : 0 < Flags.size N := by unfold Flags.size; positivity
  have hc : (2*Flags.size N^((1:ℝ)/2))^2 = 4*Flags.size N := by
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
  obtain ⟨A,hA,k,hk⟩ := rescale_bound
    (show 0 < 2*Flags.size N^((1:ℝ)/2) by positivity)
    (by rw [hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; simp only [pow_one] at ha; gcongr)
    (by rw [hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4^3),mul_pow]; gcongr)
    (by rw [hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4^2),mul_pow]; gcongr)
    (by rw [hc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4^2),mul_pow]; gcongr)
    hΔ P
  obtain ⟨g,hg⟩ := h A hA
  exact ⟨k*g,fun i j => by rw [mul_smul,hg]; exact (hk i j).trans_eq (by ring)⟩

theorem of_soluble {x : Label} {N : ℕ} {B : Mat ℤ} (hN : 1 ≤ N)
    (hx : x ∈ below Set.univ N) (hr : ¬ UpperBound.Repeated x)
    (hl : label (Glue.rationalize B) = Projection.scaled 4 x) (hs : Soluble (RealCount.realMat B)) :
    RealCount.HasBoundedRep B (128*Flags.size N^((1:ℝ)/2)) := by
  have he : (Rat.castHom ℝ).mapMatrix (Glue.rationalize B) = RealCount.realMat B := by
    ext i j
    simp [Glue.rationalize,RealCount.realMat]
  have hl' : label (RealCount.realMat B) =
      ((4:ℝ)*x.1,(4:ℝ)^3*x.2.1,(4:ℝ)^2*x.2.2.1,(4:ℝ)^2*x.2.2.2) := by
    rw [← he,map_label,hl]
    simp only [Projection.scaled,dilate,map_mul,map_ofNat,map_pow,map_intCast]
  obtain ⟨hΔ,hm,_⟩ := Projection.scaled_regular (by norm_num : (4:ℚ) ≠ 0) (mem_below.mp hx).2.2 hr
  have hd : (weier ((4:ℝ)*x.1) (4^3*x.2.1) (4^2*x.2.2.1) (4^2*x.2.2.2)).Δ ≠ 0 ∧
      (4:ℝ)^2*x.2.2.1 + 2*(4^2*x.2.2.2) ≠ 0 := by
    simpa only [map_weier_delta,map_mul,map_pow,map_ofNat,map_intCast,map_add] using
      And.intro ((map_ne_zero (Rat.castHom ℝ)).mpr hΔ) ((map_ne_zero (Rat.castHom ℝ)).mpr hm)
  obtain ⟨P,hP⟩ := exists_class hd.1 hd.2 hl' hs
  exact of_point hN hx hd.1 P hP

theorem uniform_bound :
    ∃ C ≥ (1:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ x ∈ below Set.univ N, ¬ UpperBound.Repeated x →
      ∀ B : Mat ℤ, label (Glue.rationalize B) = Projection.scaled 4 x →
      Soluble (RealCount.realMat B) → RealCount.HasBoundedRep B (C*Flags.size N^((1:ℝ)/2)) :=
  ⟨128,by norm_num,fun _ hN _ hx hr _ hl hs => of_soluble hN hx hr hl hs⟩

end TwoMarked.LocalLift.RealPlace
#print axioms TwoMarked.LocalLift.RealPlace.uniform_bound
