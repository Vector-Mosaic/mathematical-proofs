import FCBase
import HTau

/-!
# Complex conjugation of a marked lattice

An arbitrary basis of the conjugate lattice gives the conjugated
Weierstrass invariants and division values. A nonvanishing integral
chart then identifies the value with the action of complex conjugation
on the corresponding algebraic point.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Complex WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve ComplexConjugate

variable {B : ShortCurve} {n : ℕ}

private def latticeConj (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) : L.lattice ≃ M.lattice where
  toFun x := ⟨conj x.val, (h _).mp x.property⟩
  invFun x := ⟨conj x.val, (h _).mpr (by rw [conj_conj]; exact x.property)⟩
  left_inv x := Subtype.ext (conj_conj x.val)
  right_inv x := Subtype.ext (conj_conj x.val)

private theorem conj_sum (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (j : ℕ) :
    conj (L.G j) = M.G j := by
  rw [PeriodPair.G, PeriodPair.G, Complex.conj_tsum]
  simp only [map_inv₀, map_pow]
  exact (latticeConj L M h).tsum_eq (fun z => ((z : ℂ)^j)⁻¹)

private theorem conj_wp (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (z : ℂ) :
    conj (L.weierstrassP z) = M.weierstrassP (conj z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum,
    ← (latticeConj L M h).tsum_eq]
  simp only [map_sub, map_div₀, map_pow, map_one]
  rfl

private theorem conj_dwp (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (z : ℂ) :
    conj (L.derivWeierstrassP z) = M.derivWeierstrassP (conj z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← (latticeConj L M h).tsum_eq]
  simp only [map_ofNat, map_sub, map_div₀, map_pow]
  rfl

private theorem conj_order (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (z : ℂ) :
    addOrderOf (M.weierstrassPoint (conj z)) = addOrderOf (L.weierstrassPoint z) := by
  have hd (k : ℕ) : addOrderOf (L.weierstrassPoint z) ∣ k ↔
      addOrderOf (M.weierstrassPoint (conj z)) ∣ k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
      L.nsmul_weierstrassPoint_eq_zero_iff, M.nsmul_weierstrassPoint_eq_zero_iff,
      h, map_nsmul]
  exact Nat.dvd_antisymm ((hd _).mp dvd_rfl) ((hd _).mpr dvd_rfl)

private theorem conj_tuple (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (z : ℂ) :
    conj ∘ tuple L.ellipticLatticeModel (L.weierstrassPoint z) =
      tuple M.ellipticLatticeModel (M.weierstrassPoint (conj z)) := by
  simp only [tuple, Hecke.x_eq, Hecke.y_eq, coords]
  funext i
  fin_cases i <;> simp [PeriodPair.ellipticLatticeModel, PeriodPair.g₂, PeriodPair.g₃,
    map_ofNat, conj_sum L M h, conj_wp L M h, conj_dwp L M h]

private theorem conj_embed (Y : Tate.Points B.model) (r : Fin 3 → ℂ)
    (hr : Represents (embed B Y) r) :
    Represents (embed B (Tate.act B.model cc Y)) (conj ∘ r) := by
  rcases Y with _ | ⟨x,y,h⟩
  · change Represents (0 : (B.model⁄ℂ).toAffine.Point) r at hr
    change Represents (0 : (B.model⁄ℂ).toAffine.Point) (conj ∘ r)
    simpa using hr
  · change Represents (Point.some (Tate.embedding x) (Tate.embedding y) _) r at hr
    change Represents (Point.some (Tate.embedding (cc x)) (Tate.embedding (cc y)) _)
      (conj ∘ r)
    obtain ⟨hx,hy,hz⟩ := Represents.some.mp hr
    apply Represents.some.mpr
    simp only [Function.comp_apply, cc, Tate.conjugation_apply, hx, hy, map_mul]
    simpa using hz

/-- The parameter value on the conjugate lattice is the complex conjugate
of its given algebraic value. No choice of basis enters the conclusion. -/
theorem conjugate_value (P : Parameter B n) (L M : PeriodPair)
    (h : ∀ x : ℂ, x ∈ L.lattice ↔ conj x ∈ M.lattice) (z : ℂ)
    (hz : addOrderOf (L.weierstrassPoint z) = n) (Y : Tate.Points B.model)
    (hy : embed B Y = P.value L.ellipticLatticeModel (L.weierstrassPoint z)) :
    addOrderOf (M.weierstrassPoint (conj z)) = n ∧
      embed B (Tate.act B.model cc Y) =
        P.value M.ellipticLatticeModel (M.weierstrassPoint (conj z)) := by
  have hm := (conj_order L M h z).trans hz
  refine ⟨hm, ?_⟩
  obtain ⟨c,hc,he⟩ := P.covers _ _ hz
  have hu := P.regular _ _ hz c hc he
  rw [← hy] at hu
  have ht := conj_embed Y _ hu
  have he' := (map_nonzero (conj : ℂ →+* ℂ) _).mpr he
  rw [map_triple, conj_tuple L M h z] at ht he'
  exact ht.unique (P.regular _ _ hm c hc he')

#print axioms conjugate_value
end PrimeTwists.ModularMap
