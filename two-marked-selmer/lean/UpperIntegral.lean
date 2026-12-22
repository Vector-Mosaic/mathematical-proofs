import UpperLocal
import LocalLiftOrbit
import ProjectionRecovery
import GlueInvariant
import QuarticTensorMap

/-! Local integrality of the rational tensor at the common dilation.
Only the first quartic solubility test is used, including at two. -/

noncomputable section
open scoped Classical
namespace TwoMarked.UpperBound
open Glue Orbit

variable {x : Label} {B : Mat ℚ}

theorem scaled_atPlace (p : Nat.Primes) (hb : label B = Projection.scaled 4 x) :
    label (atPlace B p) =
      ((4:Local p)*x.1,(4:Local p)^3*x.2.1,(4:Local p)^2*x.2.2.1,(4:Local p)^2*x.2.2.2) := by
  rw [atPlace,map_label,hb]
  simp only [Projection.scaled,dilate,map_mul,map_ofNat,map_pow,map_intCast]

theorem scaled_good (p : Nat.Primes) (hd : (model x).Δ ≠ 0) (hr : ¬ Repeated x) :
    (weier ((4:Local p)*x.1) (4^3*x.2.1) (4^2*x.2.2.1) (4^2*x.2.2.2)).Δ ≠ 0 ∧
    (4:Local p)^2*x.2.2.1 + 2*(4^2*x.2.2.2) ≠ 0 := by
  obtain ⟨hΔ,he,_⟩ := Projection.scaled_regular (by norm_num : (4:ℚ) ≠ 0) hd hr
  simpa only [map_weier_delta,map_mul,map_pow,map_ofNat,map_intCast,map_add] using
    And.intro ((map_ne_zero (place p)).mpr hΔ) ((map_ne_zero (place p)).mpr he)

/-- The point in the right-hand side is on the original curve. Both the
integral tensor and the tested tensor have the common scaled label. -/
theorem soluble_iff_integral_representative (p : Nat.Primes) {A : Mat (Local p)}
    (hd : (model x).Δ ≠ 0) (hr : ¬ Repeated x)
    (hb : label A = ((4:Local p)*x.1,(4:Local p)^3*x.2.1,
      (4:Local p)^2*x.2.2.1,(4:Local p)^2*x.2.2.2)) :
    LocalLift.Soluble A ↔
      ∃ Q : (LocalLift.E (x.1 : Local p) x.2.1 x.2.2.1 x.2.2.2).toAffine.Point,
      ∃ g : G (Local p), LocalLift.integral (g • A) ∧
        LocalLift.Represents (LocalLift.scalePoint (m:=4) (by norm_num) Q) (g • A) := by
  constructor
  · intro hs
    obtain ⟨hΔ,he⟩ := scaled_good p hd hr
    obtain ⟨P,hP⟩ := LocalLift.exists_class hΔ he hb hs
    obtain ⟨Q,rfl⟩ := (LocalLift.scalePoint_bijective (a:=(x.1 : Local p))
      (b:=x.2.1) (r:=x.2.2.1) (s:=x.2.2.2) (by norm_num : (4 : Local p) ≠ 0)).2 P
    obtain ⟨C,hi,_,hC⟩ := LocalLift.all_at_four (Padic.norm_int_le_one x.1)
      (Padic.norm_int_le_one x.2.1) (Padic.norm_int_le_one x.2.2.1)
      (Padic.norm_int_le_one x.2.2.2) Q
    obtain ⟨g,rfl⟩ := hP C hC
    exact ⟨Q,g,hi,hC⟩
  · rintro ⟨Q,g,_,h⟩
    obtain ⟨f,hf⟩ := project_surjective g⁻¹
    have he : LocalLift.Soluble (project f • g • A) :=
      h.soluble.transform (f.property.trans_ne one_ne_zero)
    rwa [hf,inv_smul_smul] at he

theorem locally_integral
    (hd : (model x).Δ ≠ 0) (hr : ¬ Repeated x) (hb : label B = Projection.scaled 4 x)
    (hs : ∀ p : Nat.Primes, LocalLift.Soluble (atPlace B p)) :
    LocallyIntegral (rationalOrbit B) := by
  apply (local_of (B := B) rfl).mpr
  intro p
  obtain ⟨_,g,hi,_⟩ := (soluble_iff_integral_representative p hd hr
    (scaled_atPlace p hb)).mp (hs p)
  exact ⟨_,mem_choices.mpr hi⟩

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.soluble_iff_integral_representative
#print axioms TwoMarked.UpperBound.locally_integral
