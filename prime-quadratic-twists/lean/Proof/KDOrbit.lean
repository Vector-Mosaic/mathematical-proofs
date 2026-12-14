import ECGoodOrbit
import PrimeTwists.CMFrobenius

/-!
# The Galois orbit of a CM family before parametrization

At a split prime one ideal translation represents Frobenius on every
reduced j-invariant. Chebotarev realizes any requested finite action
over the quadratic field up to conjugation. Separation works on all
conjugates at once, so the same translation works in characteristic zero.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve
variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}

namespace JOrbit

private theorem degree_one {k : Type} [Field k] {W V : WeierstrassCurve k}
    [W.IsElliptic] [V.IsElliptic] (e : Isogeny W.toAffine V.toAffine)
    (he : e.degree = 1) : W.j = V.j := by
  obtain ⟨C, h, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one e he
  change C • W = V at h
  subst V
  exact (variableChange_j W C).symm

private theorem reduced_j {ρ : 𝓞 F.K →+* s.field} (D : Family s.field F ρ)
    (hp : 3 < p) (hs : kroneckerSym (NumberField.discr F.K) p = 1) :
    ∃ P : F.A, Ideal.absNorm P.val = p ∧
      ∀ i, (D.W i).j ^ p = (D.W (ClassGroup.mk0 P * i)).j := by
  obtain ⟨P,hP,z,hz,hρ⟩ := split_ideal hp hs ρ
  have hz' : z ≠ 0 := fun h => hρ (h ▸ map_zero ρ)
  refine ⟨P,hP,fun i => ?_⟩
  obtain ⟨μ,hm,_,hfac⟩ := D.inclusion P i _ rfl
  obtain ⟨ν,he⟩ := hfac z hz hz'
  have hsep := Elliptic.separable (μ := μ) (ν := ν) (by
    rw [← he]
    exact (DFunLike.congr_fun (D.type _) z).trans_ne hρ)
  obtain ⟨e,he',_⟩ := dual_frobenius μ (hm.trans hP) hsep
  have hj := degree_one (W := (D.W i).map (frobenius s.field p))
    (V := D.W (ClassGroup.mk0 P * i)) e he'
  rwa [map_j, frobenius_def] at hj

/-- A good equation gives the same invariant after scalar extension and
the expected invariant after reduction. -/
private theorem integral_j (M : Good s) :
    ∃ a : s.v.valuationSubring, (a : Tate.K) = M.W.j ∧
      IsLocalRing.residue _ a = M.bar.j := by
  let W := integralModel s.v.valuationSubring M.W
  refine ⟨W.j, ?_, (map_j W (IsLocalRing.residue _)).symm⟩
  change algebraMap s.v.valuationSubring Tate.K W.j = M.W.j
  rw [← map_j]
  exact (show ∀ Y Z : WeierstrassCurve Tate.K, ∀ [Y.IsElliptic] [Z.IsElliptic],
    Y = Z → Y.j = Z.j from by rintro _ _ _ _ rfl; rfl)
    (W⁄Tate.K) M.W (baseChange_integralModel_eq _ M.W)

private theorem congr_j (s : Fibre B p) (a b : s.v.valuationSubring)
    (he : (IsLocalRing.residue _ a) ^ p = IsLocalRing.residue _ b) :
    s.v (frob p a - (b : Tate.K)) < 1 := by
  have hz : IsLocalRing.residue _ (a ^ p - b) = 0 := by
    rw [map_sub, map_pow, he, sub_self]
  have hl := (Valuation.mem_maximalIdeal_iff _ s.v).mp
    ((IsLocalRing.residue_eq_zero_iff _).mp hz)
  change s.v ((a : Tate.K) ^ p - (b : Tate.K)) < 1 at hl
  simpa only [sub_add_sub_cancel] using s.v.map_add_lt (s.congr _ a.property) hl

theorem split_j (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (s : Fibre B p) (hp : 3 < p) (hi : kroneckerSym (NumberField.discr F.K) p = 1) :
    ∃ P : F.A, Ideal.absNorm P.val = p ∧
      ∀ i, s.v (frob p (D.W i).j - (D.W (ClassGroup.mk0 P * i)).j) < 1 := by
  obtain ⟨A,hA⟩ := integral_family s hp D hs
  obtain ⟨P,hP,hj⟩ := reduced_j (s := s) (A.fibre hp) hp hi
  have pair (i : F.Pic) :
      ∃ a : s.v.valuationSubring, (a : Tate.K) = (D.W i).j ∧
        IsLocalRing.residue _ a = ((A.fibre hp).W i).j := by
    obtain ⟨e,he,_⟩ := hA i
    obtain ⟨a,ha,hb⟩ := integral_j (A.model i)
    exact ⟨a,ha.trans (degree_one (W := D.W i) (V := A.D.W i) e he).symm,hb⟩
  refine ⟨P,hP,fun i => ?_⟩
  obtain ⟨a,ha,ha'⟩ := pair i
  obtain ⟨b,hb,hb'⟩ := pair (ClassGroup.mk0 P * i)
  rw [← ha,← hb]
  exact congr_j s a b (by rw [ha',hb',hj])

/-- A finite collection of algebraic numbers is separated at every
place away from a finite set of rational primes. -/
private theorem separates_j (Y : Set Tate.K) (hy : Y.Finite) :
    ∃ T : Finset ℕ, ∀ {p : ℕ} [Fact p.Prime] {B : ShortCurve} (s : Fibre B p), p ∉ T →
      ∀ ⦃x⦄, x ∈ Y → ∀ ⦃y⦄, y ∈ Y → s.v (x - y) < 1 → x = y := by
  let _ := hy.fintype
  have two (x y : Y) : ∃ T : Finset ℕ, ∀ {p : ℕ} [Fact p.Prime] {B : ShortCurve}
      (s : Fibre B p), p ∉ T → s.v (x.val - y.val) < 1 → x.val = y.val := by
    by_cases he : x.val = y.val
    · exact ⟨∅, fun _ _ _ => he⟩
    have h : IsAlgebraic ℤ (x.val - y.val)⁻¹ :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ Tate.K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨d,hd,hi⟩ := h.exists_integral_multiple
    refine ⟨d.natAbs.primeFactors, ?_⟩
    intro p hp B s haway hlt
    have hc : p.Coprime d.natAbs := hp.out.coprime_iff_not_dvd.mpr fun hdiv =>
      haway (Nat.mem_primeFactors.mpr ⟨hp.out,hdiv,Int.natAbs_ne_zero.mpr hd⟩)
    have hb : s.v (d • (x.val - y.val)⁻¹) ≤ 1 := by
      obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
        (hi.tower_top (A := s.v.valuationSubring))
      rw [← ha]
      exact a.property
    rw [zsmul_eq_mul, map_mul, Tate.int_unit_of_coprime s.v s.above hc, one_mul] at hb
    exact False.elim (hlt.not_ge ((s.v.one_le_val_iff (sub_ne_zero.mpr he)).mpr hb))
  choose T hT using two
  refine ⟨Finset.univ.biUnion fun x => Finset.univ.biUnion (T x), ?_⟩
  intro p hp B s ht x hx y hy he
  exact hT ⟨x,hx⟩ ⟨y,hy⟩ s (fun h => ht (Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,h⟩⟩)) he

/-- Arithmetic Frobenius after conjugation realizes any finite restriction
of an absolute automorphism and avoids a prescribed finite set of primes. -/
private theorem match_j (Y : Set Tate.K) (hy : Y.Finite) (g : GQ) (S : Finset ℕ) :
    ∃ (p : ℕ) (u : GQ), p.Prime ∧ p ∉ S ∧
      ∀ x ∈ Y, frob p (u x) = u (g x) := by
  let _ := hy.fintype
  let E := FiniteGaloisIntermediateField.adjoin ℚ Y
  let _ : NumberField E := ⟨⟩
  let π : GQ →* Gal(E/ℚ) := AlgEquiv.restrictNormalHom E
  obtain ⟨p,hp,hc,hS⟩ := Kummer.exists_prime_of_proportion
    ((primeProportion_frobenius (π g)).erase S)
  obtain ⟨v,hv⟩ := isConj_iff.mp (frob_restrict_isConj E (π g) hc)
  obtain ⟨u,hu⟩ := AlgEquiv.restrictNormalHom_surjective Tate.K v
  have he : π (frob p * u) = π (u * g) := by
    change v * π g * v⁻¹ = π (frob p) at hv
    change π u = v at hu
    rw [map_mul, map_mul, hu, ← hv, inv_mul_cancel_right]
  refine ⟨p,u,hp,hS,fun x hx => ?_⟩
  let y : E := ⟨x,FiniteGaloisIntermediateField.subset_adjoin ℚ Y hx⟩
  have hu' := congrArg (fun a : Gal(E/ℚ) => algebraMap E Tate.K (a y)) he
  change algebraMap E Tate.K ((frob p * u).restrictNormal E y) =
    algebraMap E Tate.K ((u * g).restrictNormal E y) at hu'
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes] at hu'
  exact hu'

private theorem quadratic (τ : F.K →ₐ[ℚ] Tate.K) (hs : SplitField n F)
    (g : GQ) (hg : ∀ z : F.K, g (τ z) = τ z) :
    ∃ q : QuadraticAction (NumberField.discr F.K), q.χ g = 1 := by
  let r := 2 * F.theta - 1
  have hd : 1 - 4 * F.c = NumberField.discr F.K := by
    have := hs.2.1.eq
    unfold Domain.c
    omega
  have he := congrArg (cmType τ) F.theta_relation
  rw [hd, map_pow, map_intCast] at he
  obtain ⟨q,hq⟩ := QuadraticAction.exists_of_root (NumberField.discr_ne_zero F.K) _ he
  exact ⟨q,(q.fix_iff g).mp (by rw [hq]; exact hg (r : F.K))⟩

/-- Choose one split prime realizing the given action on the original values,
with conjugation absorbed by changing the family before reduction. -/
private theorem split_match (τ : F.K →ₐ[ℚ] Tate.K) (hs : SplitField n F)
    (g : GQ) (hg : ∀ z : F.K, g (τ z) = τ z) (Y : Set Tate.K) (hy : Y.Finite)
    (S : Finset ℕ) :
    ∃ (p : ℕ) (u : GQ), p.Prime ∧ p ∉ S ∧ 3 < p ∧
      kroneckerSym (NumberField.discr F.K) p = 1 ∧ ∀ x ∈ Y, frob p (u x) = u (g x) := by
  obtain ⟨q,hq⟩ := quadratic τ hs g hg
  obtain ⟨p,u,hp,hS,he⟩ := match_j (insert q.root Y) (hy.insert _) g
    (S ∪ Finset.range 4 ∪ (NumberField.discr F.K).natAbs.primeFactors)
  simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hS
  have h3 : 3 < p := hS.1.2
  refine ⟨p,u,hp,hS.1.1,h3,?_,fun x hx => he x (Set.mem_insert_of_mem _ hx)⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : p.Coprime (NumberField.discr F.K).natAbs := hp.coprime_iff_not_dvd.mpr fun hd =>
    hS.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,Int.natAbs_ne_zero.mpr q.nonzero⟩)
  have ho : p ≠ 2 := by omega
  rw [kroneckerSym_eq_legendreSym _ p ho, ← q.at_frob_of_coprime hp ho hc]
  apply q.χ_eq_of_action
  have hf := he q.root (Set.mem_insert _ _)
  rw [(q.fix_iff g).mpr hq] at hf
  have hsq : (u q.root)^2 = (NumberField.discr F.K : Tate.K) := by
    rw [← map_pow, q.square, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans q.square.symm) with hu | hu
  · simpa [hu] using hf
  · simpa [hu] using hf

end JOrbit

open JOrbit

/-- The action over the quadratic field on the entire list of raw
j-invariants is multiplication on the class indices by one ideal class. -/
theorem family_j_translation (D : Family Tate.K F (cmType τ))
    (hs : SplitField n F) (g : GQ) (hg : ∀ z : F.K, g (τ z) = τ z) :
    ∃ c : F.Pic, ∀ i : F.Pic, g (D.W i).j = (D.W (c * i)).j := by
  let Y := ⋃ i : F.Pic, Set.range fun h : GQ => h (D.W i).j
  have hy : Y.Finite := Set.finite_iUnion fun i =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) (D.W i).j).isLocallyConstant_apply.range_finite
  have mem (i : F.Pic) (h : GQ) : h (D.W i).j ∈ Y :=
    Set.mem_iUnion.mpr ⟨i,h,rfl⟩
  obtain ⟨T,hT⟩ := separates_j Y hy
  let B : ShortCurve := ⟨1,0,by norm_num⟩
  obtain ⟨b,hb,hb'⟩ := Fibre.away B
  obtain ⟨p,u,hp,ha,h3,hi,hf⟩ := split_match τ hs g hg Y hy (T ∪ b.primeFactors)
  simp only [Finset.mem_union,not_or] at ha
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s⟩ := hb' p (hp.coprime_iff_not_dvd.mpr fun hd =>
    ha.2 (Nat.mem_primeFactors.mpr ⟨hp,hd,hb⟩))
  let U : Family Tate.K F (cmType (u.toAlgHom.comp τ)) := D.base u.toAlgHom.toRingHom
  obtain ⟨P,_,hP⟩ := split_j U hs s h3 hi
  have hj (i : F.Pic) : (U.W i).j = u (D.W i).j := map_j _ u.toAlgHom.toRingHom
  refine ⟨ClassGroup.mk0 P,fun i => u.injective ?_⟩
  have he := hP i
  rw [hj,hj,hf (D.W i).j (mem i 1)] at he
  exact hT s ha.1 (mem i (u*g)) (mem (ClassGroup.mk0 P * i) u) he

theorem family_j_orbit (D : Family Tate.K F (cmType τ))
    (hs : SplitField n F) (g : GQ) (hg : ∀ z : F.K, g (τ z) = τ z) (i : F.Pic) :
    ∃ j : F.Pic, g (D.W i).j = (D.W j).j := by
  obtain ⟨c,hc⟩ := family_j_translation D hs g hg
  exact ⟨c * i,hc i⟩

#print axioms family_j_translation
#print axioms family_j_orbit
end PrimeTwists.Descent
