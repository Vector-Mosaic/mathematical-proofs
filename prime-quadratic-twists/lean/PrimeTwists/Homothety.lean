module

public import PrimeTwists.ScalarLimit
public import PrimeTwists.ScalarAverage
public import PrimeTwists.ScalarPower
public import PrimeTwists.ScalarMixing

@[expose] public section

/-!
# A two-adic homothety without a large-image theorem

Conjugation by a second involution and an integral power cancel the
traceless first-order part of a product.  Lift exact square roots after
this cancellation.  The resulting image elements approach the scalars
while a fixed finite determinant quotient keeps them away from one.
-/

noncomputable section
namespace PrimeTwists.Kummer
open Matrix ScalarLimit ScalarRoots

variable {G : Type*} [Group G] (ρ : G →* Mat)

theorem near_of_infinite_det (g : G) (hu : ∀ m : ℕ, 0 < m → (ρ g).det ^ m ≠ 1)
    (b : ℕ) : ∃ x : G, redMat b (ρ x) = 1 ∧ (ρ x).det ≠ 1 := by
  let f := ((redMat b).toMonoidHom.comp ρ).toHomUnits
  let m := orderOf (f g)
  have hpow : f (g ^ m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  exact ⟨g ^ m, congrArg Units.val hpow, by rw [map_pow, det_pow]; exact hu m (orderOf_pos _)⟩

theorem homothety [TopologicalSpace G] [CompactSpace G] (hr : Continuous ρ)
    (hm : Mixing ρ) (c : G) (hc : c * c = 1) (hd : (ρ c).det = -1)
    (g : G) (hu : ∀ m : ℕ, 0 < m → (ρ g).det ^ m ≠ 1) :
    ∃ z : G, ∃ u : ℤ_[2], u ≠ 1 ∧ ρ z = u • (1:Mat) := by
  obtain ⟨h,ha⟩ := hm.trace_ne_two c hc hd
  obtain ⟨l,hs⟩ := eventual_square_roots ρ hr
  let b := max l 2
  have hb : 2 ≤ b := le_max_right _ _
  obtain ⟨x,hx,hx'⟩ := near_of_infinite_det ρ g hu b
  have hx4 := det_congr (lower_one hb hx)
  obtain ⟨k,hk⟩ := scalar_power _ ha _ hx' hx4
  apply exists_scalar ρ hr k
  intro t
  obtain ⟨r,har,hdet⟩ := hk (b+t)
  obtain ⟨y,hy,hey,s,hys⟩ := scalar_average ρ c h (x^(2^t)) hc hd (b+t) r
    (by rw [map_pow]; exact square_depth hb hx t) har
  obtain ⟨z,hz,hez⟩ := iter_roots ρ (b:=b)
    (fun n hn => hs n ((le_max_left _ _).trans hn)) t y hy
  refine ⟨z,?_,?_⟩
  · apply peel (lower_one hb hz) t t
    rw [hez]
    exact off_congr (lower (by omega) hys)
  · have hdz : (ρ z).det = (ρ x).det ^ (4+2*r) := by
      apply pow_two_injective (det_congr (lower_one hb hz)) (by rw [map_pow, hx4, one_pow]) t
      rw [← det_pow, hez, hey, map_pow, det_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [hdz]
    exact hdet

#print axioms homothety
end PrimeTwists.Kummer
