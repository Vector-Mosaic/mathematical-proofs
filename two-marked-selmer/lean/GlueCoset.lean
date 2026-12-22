import GlueIntersection
import LocalLift

/-!
# Integral transformations at one finite place

The right cosets K g retain the stabilizer contribution. Passing instead to
the tensor orbit would lose some of these cosets.
-/

open TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

variable {p : ℕ} [Fact p.Prime]

abbrev LocalCoset (p : ℕ) [Fact p.Prime] := Quotient (QuotientGroup.rightRel (K p))

def localClass (g : G ℚ_[p]) : LocalCoset p := Quotient.mk _ g

theorem localClass_eq_iff {g h : G ℚ_[p]} :
    localClass g = localClass h ↔ h * g⁻¹ ∈ K p := Quotient.eq.trans QuotientGroup.rightRel_apply

def choices (B : Mat ℚ_[p]) : Set (LocalCoset p) :=
  {q | ∃ g, localClass g = q ∧ LocalLift.integral (g • B)}

theorem pair_integral {A C : Orbit.Small ℚ_[p]} (hA : LocalUnit A) (hC : LocalUnit C) :
    LocalLift.integral (pair A C) := fun _ _ => LocalLift.mul_le (hA.1 _ _) (hC.1 _ _)

theorem mat_mul_integral {A B : Mat ℚ_[p]} (hA : LocalLift.integral A) (hB : LocalLift.integral B) :
    LocalLift.integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  exact LocalLift.add_le (LocalLift.add_le (LocalLift.add_le
    (LocalLift.mul_le (hA _ _) (hB _ _)) (LocalLift.mul_le (hA _ _) (hB _ _)))
    (LocalLift.mul_le (hA _ _) (hB _ _))) (LocalLift.mul_le (hA _ _) (hB _ _))

theorem K_preserves {g : G ℚ_[p]} {B : Mat ℚ_[p]} (hg : g ∈ K p) (hB : LocalLift.integral B) :
    LocalLift.integral (g • B) := by
  obtain ⟨u,hu,rfl⟩ := mem_K.mp hg
  rw [project_smul, G'.smul_def, transform]
  have h := mem_integral.mp hu
  exact mat_mul_integral (mat_mul_integral (pair_integral (h 0) (h 1)) hB)
    fun i j => pair_integral (h 2) (h 3) j i

theorem mem_choices {B : Mat ℚ_[p]} {g : G ℚ_[p]} :
    localClass g ∈ choices B ↔ LocalLift.integral (g • B) := by
  constructor
  · rintro ⟨v,hv,he⟩
    have h := K_preserves (localClass_eq_iff.mp hv) he
    rwa [mul_smul, inv_smul_smul] at h
  · exact fun h => ⟨g,rfl,h⟩

theorem choices_one {B : Mat ℚ_[p]} :
    localClass 1 ∈ choices B ↔ LocalLift.integral B := by
  rw [mem_choices, one_smul]

end TwoMarked.Glue
