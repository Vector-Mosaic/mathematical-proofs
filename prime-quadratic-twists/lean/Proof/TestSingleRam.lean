import KDPlaces
import TestWitness
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

noncomputable section
namespace PrimeTwists.Witness
open Descent TauCeti DirichletCharacter
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

private theorem ramified_root (g : GQ) (a : ZMod p) (ha : ¬ IsSquare a)
    (hg : ∀ z : Tate.K, z ^ p = 1 → g z = z ^ a.val)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation Tate.K Γ) :
    ∃ t : Tate.K, v t ^ 2 = v p ∧ g t = -t := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Tate.K p
  let χ : DirichletCharacter ℤ p := quadraticChar (ZMod p)
  let ψ := χ.ringHomComp (Int.castRingHom Tate.K)
  have hχ : χ.IsQuadratic := quadraticChar_isQuadratic _
  have hψ : ψ.IsQuadratic := hχ.comp _
  have ha0 : a ≠ 0 := by intro h; exact ha (h.symm ▸ IsSquare.zero)
  have hx : ψ a = -1 := by
    have hn : χ a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
    unfold ψ
    rw [MulChar.ringHomComp_apply, hn, map_neg, map_one]
  have hne : ψ ≠ 1 := by
    intro h
    rw [h, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)] at hx
    norm_num at hx
  have he : ((hζ.autToPow ℚ g : (ZMod p)ˣ) : ZMod p) = a := by
    have hh := (hζ.autToPow_spec ℚ g).trans (hg ζ hζ.pow_eq_one)
    exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hh)
  refine ⟨gaussSumOfPrimitiveRoot χ hζ,?_,?_⟩
  · have hsq : (gaussSumOfPrimitiveRoot χ hζ) ^ 2 = ψ (-1) * (p : Tate.K) := by
      simpa only [ZMod.card, gaussSumOfPrimitiveRoot_def, ψ] using gaussSum_sq hne hψ
        (AddChar.zmodChar_primitive_of_primitive_root p hζ)
    have hχ1 : ψ (-1) = 1 ∨ ψ (-1) = -1 :=
      sq_eq_one_iff.mp (by rw [← map_pow, neg_sq, one_pow, map_one])
    rw [← map_pow, hsq, map_mul]
    rcases hχ1 with h|h <;> simp [h]
  · rw [map_gaussSumOfPrimitiveRoot]
    change ψ⁻¹ _ * _ = _
    rw [hψ.inv, he, hx, neg_one_mul]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation Tate.K Γ)
  (hpv : v (p : Tate.K) < 1) (h2 : p ≠ 2) (g : GQ)
  (hg : ∀ x, v x ≤ 1 → v (g x - x) < 1)

include hpv h2 hg in
private theorem unit_ne_neg {x : Tate.K} (hx : v x = 1) : g x ≠ -x := by
  have hu : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  have h2v : v 2 = 1 := by
    simpa using Tate.int_unit_of_coprime v hpv (d := 2) hu
  intro h
  have hl := hg x hx.le
  rw [h, show -x-x = -(2*x) by ring, v.map_neg, map_mul, h2v, hx, one_mul] at hl
  exact lt_irrefl _ hl

include hpv h2 hg in
theorem inertia_split {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d)
    (hs : Squarefree D) (hd : p ∣ D.natAbs) (hc : p.Coprime d.natAbs)
    (a : ZMod p) (ha : ¬ IsSquare a)
    (hga : ∀ z : Tate.K, z ^ p = 1 → g z = z ^ a.val) :
    qD.χ g = -1 ∧ qd.χ g = 1 := by
  obtain ⟨t, hv, ht⟩ := ramified_root g a ha hga v
  obtain ⟨x, hx⟩ := Int.natCast_dvd.mpr hd
  have hc' : p.Coprime x.natAbs := Nat.coprime_of_squarefree_mul (by
    simpa [hx, Int.natAbs_mul] using Int.squarefree_natAbs.mpr hs)
  have hq : v (qD.root / t) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    rw [map_div₀, div_pow, hv, ← map_pow, qD.square, hx, Int.cast_mul, Int.cast_natCast,
      map_mul, Tate.int_unit_of_coprime v hpv hc', mul_one]
    exact div_self (v.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hr : v qd.root = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    rw [← map_pow, qd.square, Tate.int_unit_of_coprime v hpv hc]
  constructor
  · refine (Int.units_eq_one_or (qD.χ g)).resolve_left (fun h => ?_)
    exact unit_ne_neg v hpv h2 g hg hq (by rw [map_div₀, (qD.fix_iff _).mpr h, ht, div_neg])
  · exact (Int.units_eq_one_or (qd.χ g)).resolve_right
      (fun h => unit_ne_neg v hpv h2 g hg hr ((qd.neg_iff _).mpr h))

#print axioms inertia_split
end PrimeTwists.Witness
