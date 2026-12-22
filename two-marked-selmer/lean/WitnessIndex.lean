import WitnessMass
import WitnessReduction
/-! The local quotient by doubling has at most four elements at odd primes.
We use the local Kummer index formula and the geometric two-torsion count. -/

noncomputable section
open WeierstrassCurve IsDedekindDomain
open scoped Classical WeierstrassCurve
namespace TwoMarked.Witness

lemma two_torsion_bound {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) ≤ 4 := by
  let f := algebraMap K (SeparableClosure K)
  let V := W.map f
  have hv : Nat.card (Submodule.torsionBy ℤ V.toAffine.Point 2) = 4 := by
    convert V.natCard_torsionBy (n := 2) (by norm_num) with P
    simp only [Submodule.mem_torsionBy_iff, AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup]
    convert Iff.rfl
    decide
  have : Finite (Submodule.torsionBy ℤ V.toAffine.Point 2) := V.finite_torsionBy (by decide)
  rw [← hv]
  exact Nat.card_le_card_of_injective _ (W.torsionMapAlong_injective f 2)

variable {p : ℕ} [Fact p.Prime]

theorem mod2_local (hp : 101 ≤ p) {x : Label} (hx : Frequency.residue p x ∈ splitGood p) :
    let W := (model x)⁄ℚ
    let G := (W⁄ℚ_[p]).toAffine.Point
    let D := (nsmulAddMonoidHom (α := G) 2).range
    Finite (G ⧸ D) ∧ Nat.card (G ⧸ D) ≤ 4 := by
  have hd : (model x).Δ ≠ 0 := fun he =>
    good_reduction hp (Or.inl hx) (by rw [he]; exact dvd_zero _)
  have : ((model x)⁄ℚ).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hd
  let V := ((model x)⁄ℚ)⁄ℚ_[p]
  obtain ⟨hf,_,he⟩ := local_formula p V
  rw [ite_eq_right (by omega : p ≠ 2), mul_one] at he
  exact ⟨hf,he.trans_le (two_torsion_bound V)⟩

#print axioms mod2_local
end TwoMarked.Witness
