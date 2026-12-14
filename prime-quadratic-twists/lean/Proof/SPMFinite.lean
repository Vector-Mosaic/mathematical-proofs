import SPMMixing
import PrimeTwists.Homothety

/-!
# Reduction of a nonidentity scalar

Write u−1 as a unit times a power of ℓ. The power gives one positive
integer C at all levels. Reducing the inverse unit gives the coefficient
of u−1, even when the image of u at a small level is one.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Matrix

theorem scalar_difference {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]} (hu : u ≠ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, ∃ c : ℕ,
      (c : ZMod (ℓ^j)) * (PadicInt.toZModPow j u - 1) = (C : ZMod (ℓ^j)) := by
  let ε := PadicInt.unitCoeff (sub_ne_zero.mpr hu)
  have h : u - 1 = (ε : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (u-1).valuation :=
    PadicInt.unitCoeff_spec (sub_ne_zero.mpr hu)
  have he : (↑(ε⁻¹) : ℤ_[ℓ]) * (u - 1) = ((ℓ ^ (u-1).valuation : ℕ) : ℤ_[ℓ]) := by
    calc
      _ = ↑(ε⁻¹) * ((ε : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (u-1).valuation) := congrArg _ h
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul, Nat.cast_pow]
  have hp : ℓ.Prime := Fact.out
  refine ⟨ℓ ^ (u-1).valuation, pow_pos hp.pos _, ?_⟩
  intro j
  refine ⟨(PadicInt.toZModPow j (↑(ε⁻¹) : ℤ_[ℓ])).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ← map_one (PadicInt.toZModPow j), ← map_sub, ← map_mul, he,
    map_natCast]

/-- At the prime two the established homothety theorem applies directly
to the chosen coordinates, regardless of the basis of the two-adic tower. -/
theorem scalar_two {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (r : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (hr : Continuous r) (hm : Mixing r)
    (c : G) (hc : c * c = 1) (hd : (r c).det = -1) (g : G)
    (hu : ∀ m : ℕ, 0 < m → (r g).det ^ m ≠ 1) :
    ∃ σ : G, ∃ u : ℤ_[2], u ≠ 1 ∧ r σ = u • 1 :=
  Kummer.homothety r hr hm c hc hd g hu

#print axioms scalar_difference
#print axioms scalar_two

end PrimeTwists.ShaProof
