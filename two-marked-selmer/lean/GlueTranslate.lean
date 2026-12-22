import GlueProduct

/-! # Independence of local multiplicities from the rational representative -/

noncomputable section
open TwoMarked.Orbit
namespace TwoMarked.Glue
variable {p : ℕ} [Fact p.Prime]

/-- Right multiplication is well-defined on the local cosets. -/
def localMul (h : G ℚ_[p]) : LocalCoset p → LocalCoset p :=
  Quotient.lift (fun g => localClass (g*h)) fun _ _ he => by
    rw [localClass_eq_iff, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
    exact QuotientGroup.rightRel_apply.mp he

@[simp] theorem localMul_mk (h g : G ℚ_[p]) :
    localMul h (localClass g) = localClass (g*h) := rfl

def coset_translate (h : G ℚ_[p]) : LocalCoset p ≃ LocalCoset p where
  toFun := localMul h⁻¹
  invFun := localMul h
  left_inv q := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    change localClass (u * h⁻¹ * h) = localClass u
    rw [inv_mul_cancel_right]
  right_inv q := by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    change localClass (u * h * h⁻¹) = localClass u
    rw [mul_inv_cancel_right]

def choices_translate (h : G ℚ_[p]) (B : Mat ℚ_[p]) : ↥(choices B) ≃ ↥(choices (h • B)) :=
  Equiv.subtypeEquiv (coset_translate h) fun q => by
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    change localClass u ∈ choices B ↔ localClass (u*h⁻¹) ∈ choices (h • B)
    rw [mem_choices,mem_choices,mul_smul,inv_smul_smul]

def at_translate (B : Mat ℚ) (u : G ℚ) (p : Nat.Primes) :
    At B p ≃ At (u • B) p := by
  unfold At atPlace
  rw [G.map_smul]
  exact choices_translate _ _

theorem fibre_smul (B : Mat ℚ) (u : G ℚ) : fibre (u • B) = fibre B := by
  have h : rationalOrbit (u • B) = rationalOrbit B := rationalOrbit_eq.mpr ⟨u,rfl⟩
  simp only [fibre,h]

theorem trivial_stabilizer_smul {B : Mat ℚ} (hB : ∀ g : G ℚ, g • B = B → g = 1)
    (u : G ℚ) (v : G ℚ) (h : v • u • B = u • B) : v = 1 := by
  have he := hB (u⁻¹ * (v * u)) (by rw [mul_smul,mul_smul,h,inv_smul_smul])
  exact mul_right_cancel (show v * u = 1 * u by rw [one_mul]; exact (inv_mul_eq_one.mp he).symm)

end TwoMarked.Glue
