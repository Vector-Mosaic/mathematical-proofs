import ECTwoNeighbors
import ECTwoMarked
import ECTwoVal
import ECTwoFormula

/-!
# Integral j-invariants in an ideal family

A least valuation above one would force both marked parameters of
the two outgoing ideal isogenies to be small. Uniqueness of the small
parameter contradicts the distinct kernels.
-/

namespace PrimeTwists.Elliptic.Family
open Canonical Specialize TauCeti
open scoped Classical NumberField WeierstrassCurve

variable {K Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [LinearOrderedCommGroupWithZero Γ] {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K} {n : ℕ}

/-- Every member of the family has integral j at a valuation with 2 a unit. -/
theorem bounded_j (D : Family K F ρ) (hs : SplitField n F) (v : Valuation K Γ)
    (h2 : v 2 = 1) (i : F.Pic) : v (D.W i).j ≤ 1 := by
  by_contra! hi
  let S := {r : F.Pic | 1 < v (D.W r).j}
  obtain ⟨r,hr,hmin⟩ := Set.exists_min_image S (fun j => v (D.W j).j)
    (Set.toFinite S) ⟨i,hi⟩
  change 1 < v (D.W r).j at hr
  have h0 : (D.W r).j ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact hr.not_ge zero_le_one
  have h1728 : (D.W r).j ≠ 1728 := by
    intro h
    apply hr.not_ge
    rw [h, ← Nat.cast_ofNat]
    exact natCast_mem v.valuationSubring 1728
  have small (j : F.Pic) (t : K)
      (h : (D.W r).j * t = (t + 16)^3) (h' : (D.W j).j * t^2 = (t + 256)^3) :
      v t < 1 := by
    by_contra ht
    obtain ⟨hj,hlt⟩ := lower_neighbor v h2 hr h h' ht
    exact hlt.not_ge (hmin j hj)
  obtain ⟨j,k,φ,ψ,P,Q,hφ,hψ,hP,hQ,hPQ,h2P,h2Q,hφP,hψQ⟩ := two_neighbors D hs r
  obtain ⟨-,-,hp,hp'⟩ := two_formula φ hφ P hP hφP
  obtain ⟨-,-,hq,hq'⟩ := two_formula ψ hψ Q hQ hψQ
  apply mark_ne P Q h2P hP h2Q hQ hPQ h0 h1728
  exact small_unique v h2 hr (small j _ hp hp') (small k _ hq hq') hp hq

#print axioms bounded_j
end PrimeTwists.Elliptic.Family
