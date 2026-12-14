import SPALimit
import SPMPower

/-!
# A nontrivial integral scalar at every prime

Averaging twice cancels the nonscalar leading term. Extracting roots in
the compact image then brings each element back to a fixed congruence
subgroup, while retaining a growing accuracy in the scalar approximation.
A single determinant quotient excludes the identity throughout the limit.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Matrix Scalar

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]

private theorem near_of_infinite_det (ρ : G →* Mat ℓ) (g : G)
    (hu : ∀ m : ℕ, 0 < m → (ρ g).det ^ m ≠ 1) (b : ℕ) :
    ∃ x : G, redMat ℓ b (ρ x) = 1 ∧ (∀ m : ℕ, 0 < m → (ρ x).det ^ m ≠ 1) := by
  let f := ((redMat ℓ b).toMonoidHom.comp ρ).toHomUnits
  let m := orderOf (f g)
  have hpow : f (g ^ m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  refine ⟨g ^ m, congrArg Units.val hpow, fun n hn => ?_⟩
  rw [map_pow, det_pow, ← pow_mul]
  exact hu (m*n) (Nat.mul_pos (orderOf_pos _) hn)

theorem homothety [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (hr : Continuous ρ)
    (c : G) (hc : c * c = 1) (hd : (ρ c).det = -1)
    (hm : ∃ h : G, (ρ c * ρ h * ρ c * ρ h⁻¹).trace ≠ 2)
    (g : G) (hu : ∀ m : ℕ, 0 < m → (ρ g).det ^ m ≠ 1) :
    ∃ z : G, ∃ u : ℤ_[ℓ], u ≠ 1 ∧ ρ z = u • (1 : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) := by
  obtain ⟨h,ha⟩ := hm
  obtain ⟨l,hs⟩ := eventual_roots ρ hr
  let b := max l 2
  have hb : 2 ≤ b := le_max_right _ _
  obtain ⟨x,hx,hx'⟩ := near_of_infinite_det ρ g hu b
  have hx₂ := det_congr (lower_one hb hx)
  obtain ⟨k,hk⟩ := scalar_power _ ha _ hx'
  apply exists_scalar ρ hr k
  intro t
  obtain ⟨r,har,hdet⟩ := hk (b+t)
  obtain ⟨y,hy,hey,s,hys⟩ := scalar_average ρ c h (x^(ℓ^t)) hc hd (b+t) r
    (by rw [map_pow]; exact pow_depth hb hx t) har
  obtain ⟨z,hz,hez⟩ := iter_roots ρ (b:=b)
    (fun n hn => hs n ((le_max_left _ _).trans hn)) t y hy
  refine ⟨z,?_,?_⟩
  · apply peel (lower_one hb hz) t t
    rw [hez]
    exact off_congr (lower (by omega) hys)
  · have hdz : (ρ z).det = (ρ x).det ^ (4+2*r) := by
      apply pow_prime_injective (det_congr (lower_one hb hz)) (by rw [map_pow, hx₂, one_pow]) t
      rw [← det_pow, hez, hey, map_pow, det_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hdz]
    exact hdet

#print axioms homothety
end PrimeTwists.ShaProof
