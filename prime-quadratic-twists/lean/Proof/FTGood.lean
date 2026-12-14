import FTBase
import HCompare
import LocalRecurrence

/-!
# The Hecke difference for the local prime coefficient

The integral equation in a chosen fibre is smooth. Its rational
coefficients lift to the valuation ring of the rational completion,
where the smooth equation is already minimal. Thus the trace used in
the geometric calculation is the local coefficient of the curve.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Descent Elliptic.Specialize Hecke Canonical WeierstrassCurve IsLocalRing
open scoped Classical WeierstrassCurve UpperHalfPlane NumberField

variable {B : ShortCurve} {p n : ℕ}

private theorem trace_equiv {k l : Type} [Field k] [Field l] [Finite k] [Finite l]
    (W : WeierstrassCurve k) (e : k ≃+* l) :
    W.frobeniusTrace = (W.map e.toRingHom).frobeniusTrace := by
  have h : W.pointCount = (W.map e.toRingHom).pointCount := by
    rw [pointCount_def, pointCount_def]
    apply congrArg (· + 1)
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_
    intro z
    exact (W.toAffine.map_equation e.toRingHom.injective z.1 z.2).symm
  rw [frobeniusTrace_def, frobeniusTrace_def, h, Nat.card_congr e.toEquiv]

section Lift

variable [Fact p.Prime] (s : Fibre B p)
    {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [CharZero K] [Algebra ℚ K] [Algebra R K]
    (f : ZMod p →+* ResidueField R)

private theorem lift_coeff (x : s.v.valuationSubring) (q : ℚ)
    (hx : algebraMap s.v.valuationSubring Tate.K x = algebraMap ℚ Tate.K q) :
    ∃ y : R, algebraMap R K y = algebraMap ℚ K q ∧
      residue R y = f ((q.num : ZMod p) / (q.den : ZMod p)) := by
  have h : x * (q.den : s.v.valuationSubring) = (q.num : s.v.valuationSubring) := by
    apply (Valuation.valuationSubring.integers s.v).hom_inj
    rw [map_mul, map_natCast, map_intCast, hx]
    have he : algebraMap ℚ Tate.K q = (q : Tate.K) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Tate.K) q
    rw [he, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hd : (q.den : ZMod p) ≠ 0 := by
    have hr := congrArg (residue s.v.valuationSubring) h
    rw [map_mul, map_natCast, map_intCast] at hr
    have hc : IsCoprime (q.num : s.field) (q.den : s.field) := by
      simpa only [Int.cast_natCast] using (q.isCoprime_num_den.intCast (R := s.field))
    intro hz
    have h₀ : (q.den : s.field) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) s.field), hz, map_zero]
    exact (hc.ne_zero_or_ne_zero.resolve_right (not_not.mpr h₀))
      (by rw [← hr, h₀, mul_zero])
  have hr : (q.den : ResidueField R) ≠ 0 := by
    rw [← map_natCast f]
    exact (map_ne_zero_iff f f.injective).mpr hd
  have hu : IsUnit (q.den : R) :=
    (residue_ne_zero_iff_isUnit _).mp (by rwa [map_natCast])
  let y : R := q.num * (↑(hu.unit⁻¹) : R)
  have hy : y * (q.den : R) = q.num := by
    unfold y
    rw [mul_assoc, hu.val_inv_mul, mul_one]
  refine ⟨y, ?_, ?_⟩
  · have he : algebraMap ℚ K q = (q : K) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
    rw [he, Rat.cast_def, eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero),
      ← map_natCast (algebraMap R K), ← map_mul, hy, map_intCast]
  · rw [map_div₀, map_intCast, map_natCast, eq_div_iff hr,
      ← map_natCast (residue R), ← map_mul, hy, map_intCast]

private theorem lift_equation :
    ∃ W : WeierstrassCurve R, W⁄K = B.model⁄K ∧ W.map (residue R) = s.C.map f := by
  let D := integralModel s.v.valuationSubring (B.model⁄Tate.K)
  have he : s.C = Tate.reducedEquation B.model p := by
    apply WeierstrassCurve.map_injective (algebraMap (ZMod p) s.field).injective
    exact s.eqn.symm.trans (Tate.residue_integralModel (p := p) s.v B.model)
  obtain ⟨a₁,h₁,r₁⟩ := lift_coeff (K := K) s f D.a₁ B.model.a₁ (integralModel_a₁_eq _ _)
  obtain ⟨a₂,h₂,r₂⟩ := lift_coeff (K := K) s f D.a₂ B.model.a₂ (integralModel_a₂_eq _ _)
  obtain ⟨a₃,h₃,r₃⟩ := lift_coeff (K := K) s f D.a₃ B.model.a₃ (integralModel_a₃_eq _ _)
  obtain ⟨a₄,h₄,r₄⟩ := lift_coeff (K := K) s f D.a₄ B.model.a₄ (integralModel_a₄_eq _ _)
  obtain ⟨a₆,h₆,r₆⟩ := lift_coeff (K := K) s f D.a₆ B.model.a₆ (integralModel_a₆_eq _ _)
  rw [he]
  exact ⟨⟨a₁,a₂,a₃,a₄,a₆⟩, WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆,
    WeierstrassCurve.ext r₁ r₂ r₃ r₄ r₆⟩

end Lift

private theorem trace_local [Fact p.Prime] (s : Fibre B p)
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra ℚ K] [Algebra R K] [IsFractionRing R K] [Finite (ResidueField R)]
    (e : ZMod p ≃+* ResidueField R) :
    s.C.frobeniusTrace = (((B.model⁄K).minimal R).reduction R).frobeniusTrace := by
  obtain ⟨W,hW,hR⟩ := lift_equation (K := K) s e.toRingHom
  have hu : IsUnit W.Δ := by
    rw [← residue_ne_zero_iff_isUnit, ← map_Δ, hR]
    exact (s.C.map e.toRingHom).isUnit_Δ.ne_zero
  have hm : IsMinimal R (B.model⁄K) := by
    rw [← hW]
    exact isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R W (Or.inl hu)
  have hi : integralModel R (B.model⁄K) = W :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      ((baseChange_integralModel_eq _ _).trans hW.symm)
  obtain ⟨D,hD⟩ := (B.model⁄K).exists_smul_eq_minimal R
  obtain ⟨C,hC⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  rw [← hC, variableChange_frobeniusTrace, WeierstrassCurve.reduction, hi, hR]
  exact trace_equiv _ e

open IsDedekindDomain

attribute [local instance 2000] HeightOneSpectrum.instAlgebraAdicCompletion

/-- The geometric trace agrees with the trace of the chosen minimal
equation at every prime admitting such a fibre. -/
theorem fibre_trace_prime [Fact p.Prime] (s : Fibre B p) (hp : p.Prime) :
    fibreTrace s = (primeReduction B p hp).frobeniusTrace := by
  let v := primePlace p hp
  let k := ResidueField (v.adicCompletionIntegers ℚ)
  let : Fintype k := Fintype.ofFinite k
  have hc : Fintype.card k = p :=
    Nat.card_eq_fintype_card.symm.trans ((TwistCoefficients.residue_card v).trans
      (primePlace_norm p hp))
  have ht : fibreTrace s = s.C.frobeniusTrace := by
    rw [frobeniusTrace_def, pointCount_eq_card_point, Nat.card_zmod]
  refine ht.trans ?_
  unfold primeReduction
  exact trace_local (R := v.adicCompletionIntegers ℚ) (K := v.adicCompletion ℚ)
    s (ZMod.ringEquivOfPrime k hp hc)

/-- The geometric Hecke sum minus the prime coefficient times the original
map is constant on the upper half-plane at all sufficiently large primes. -/
theorem along_hecke (P : Parameter B n) (hn : n ≠ 0) :
    ∃ N : ℕ, ∀ p > N, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      ∃ R : (B.model⁄ℂ).toAffine.Point, ∀ τ : ℍ,
        along P p (primeReduction B p hp).frobeniusTrace τ = R := by
  obtain ⟨N,hN⟩ := total_finite P hn
  obtain ⟨M,hM,hs⟩ := Fibre.away B
  refine ⟨max (max N M) n, ?_⟩
  intro p hp hp'
  let : Fact p.Prime := ⟨hp'⟩
  have hc : p.Coprime n := hp'.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (by omega))
  obtain ⟨s⟩ := hs p (hp'.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hM) (by omega)))
  obtain ⟨R,hR⟩ := ctotal_constant P hn p hc (fibreTrace s)
    (fun V _ ↦ ctotal_algebraic P hn hc _ s (hN p (by omega) s) V)
  refine ⟨R, fun τ ↦ ?_⟩
  rw [← fibre_trace_prime s hp', ← ctotal_along P hn p hc _ τ _ (period_directions p τ)]
  exact hR _ inferInstance _ (atTau_order τ hn) _ _

#print axioms fibre_trace_prime
#print axioms along_hecke

end PrimeTwists.ModularMap
