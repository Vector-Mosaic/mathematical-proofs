import FCSign
import PrimeTwists.RootFormula

/-!
# The rank dictated by the sign of the varying twist

Exchange the two factors of the discriminant. The genus sum is unchanged,
so the reflection formula applies directly to the varying factor.
-/

noncomputable section

namespace PrimeTwists.ModularMap
open Elliptic.Specialize Canonical TauCeti
open scoped Classical NumberField WeierstrassCurve

theorem pair_ordinal {w : ShortCurve → ℤˣ} (hw : ClassicalModularity conductor w)
    (P : ∀ E, Parameter E (conductor E)) (hr : ∀ E, Reflected (P E) (w E))
    (B : ShortCurve) {D d : ℤ} (h : HeegnerPair (conductor B) D d)
    (Y : ClassPoint B D d) (hc : collection (fun E => (P E).images) B D d Y)
    (hy : addOrderOf Y.point = 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist d hd).rank = (minimumRank (w (B.twist d hd) : ℤ) : Cardinal) := by
  obtain ⟨S, R, Z, a, rfl⟩ := hc
  have hb : 2 < d.natAbs := by
    have := h.modd.eq
    have := h.other
    omega
  let X : Images := fun E => (P E).images
  have hp : Parametrizes B (P B) X := fun _ _ _ _ => rfl
  have hx : addOrderOf ((S.reverse hb).value X) = 0 := by
    rw [S.reverse_value, S.value_eq R]
    exact (congrArg addOrderOf Z.h).trans hy
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast h.fixed.ne_zero
  obtain ⟨hsum, hsign⟩ := (hr B).ranks_of_parametrizes hp (S.reverse hb) hx hd hD
  have hcop := (Rankin.coprime h (conductor_ne B)).2
  have hw' := hw.modular.root_kronecker B hd h.varying h.modd hcop
    (B.goodAtDivisors_of_coprime hcop)
  rw [← hw'] at hsign
  rcases Int.units_eq_one_or (w (B.twist d hd)) with hs | hs
  · have hn : (B.twist d hd).rank ≠ 1 := by simpa [hs] using hsign
    have hle : (B.twist d hd).rank ≤ 1 := le_self_add.trans hsum.le
    simpa [minimumRank, hs] using (Cardinal.le_one_iff.mp hle).resolve_right hn
  · simpa [minimumRank, hs] using hsign.mpr (by simp [hs])

#print axioms pair_ordinal

end PrimeTwists.ModularMap
