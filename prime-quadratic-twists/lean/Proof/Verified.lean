import PrimeTwists
import KDSeed
import OnEquation
import TestSingle
import SExamples
import SStandard
import XTwists
import XFive
import TestWitness
import ECClassical
import TwoProof
import StandardCounts
import OneSeed
import ModularData
import OneRankLaw
import ElevenClasses
import ZeroOnly
import Specialize
import PlaceExtension
import Theorems.Thm_CuspForm_IsEigenformWith_exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt

/-!
# Transfer at every two-adic embedding and the remaining inputs to the twist theorem

The transfer theorem concerns a modular product and a nonzero coefficient.
The arithmetic applications use a common family of CM points.
-/

noncomputable section
namespace PrimeTwists.Verified
open HeckeRing.GL2 UpperHalfPlane TauCeti ComplexAdic
open scoped UpperHalfPlane WeierstrassCurve

theorem representation : Aux.GammaOneRepresentation :=
  @CuspForm.IsEigenformWith.exists_galoisRepAdic_charpoly_frobenius_eq_and_isUnramifiedAt
#print axioms representation

/-- Weight-two representations, with arithmetic Frobenius at every good odd prime. -/
theorem weight_two (ι : ℂ →+* B) : Deligne ι := Aux.deligne_at representation ι

/-- Exact transfer. The witnessing coefficient need not be indexed by a prime.
There is no integrality or discreteness hypothesis on the coefficient sequence. -/
theorem exact_prime_transfer (ι : ℂ →+* B)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (v : Seed.PadicUnits S hS)
    (hsq : ∀ n : ℕ, Seed.AtUnits S hS v n → ¬ IsSquare n)
    {A M P : ℕ} [NeZero P] (hA : 0 < A) (hAS : A.primeFactors ⊆ S)
    (hM : 0 < M) (h8 : 8 ∣ M) (hMS : ∀ p ∈ S, p ∣ M)
    (hP : P.primeFactors = S) {ξ : (ZMod P)ˣ →* ℂˣ}
    (W : modFormCharSpace 2 ξ) (f : ℍ → ℂ) (F : ℕ → ℂ)
    (hW : ⇑W.val = f * LatticeTheta.unary (A * M))
    (hF : ∀ z : ℍ, HasSum (fun n : ℕ => F n * Function.Periodic.qParam 1 z ^ n) (f z))
    (hw : ∃ n, Seed.AtUnits S hS v n ∧ F (A*n) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ n, Seed.AtUnits S hS v n → ‖ι (F (A*n))‖ ≤ r) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ‖ι (F (A*p))‖ = r) :=
  PrimeTwists.exact_prime_transfer ι (weight_two ι)
    S h2 hS v hsq hA hAS hM h8 hMS hP W f F hW hF hw

#check weight_two
#check exact_prime_transfer
#print axioms weight_two
#print axioms exact_prime_transfer

open IsDedekindDomain
open scoped NumberField

/-- Proposition 6.1 with the finite place itself as data. The valuation
is multiplicative in Mathlib, so the maximum of this valuation is the
minimum of the additive valuation of the paper. Only the coefficients in
the prescribed square classes are assumed to lie in the number field. -/
theorem prime_transfer_at_place
    (K : Type) [Field K] [NumberField K] (κ : K →+* ℂ)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}))
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (v : Seed.PadicUnits S hS)
    (hsq : ∀ n : ℕ, Seed.AtUnits S hS v n → ¬ IsSquare n)
    {A M P : ℕ} [NeZero P] (hA : 0 < A) (hAS : A.primeFactors ⊆ S)
    (hM : 0 < M) (h8 : 8 ∣ M) (hMS : ∀ p ∈ S, p ∣ M)
    (hP : P.primeFactors = S) {ξ : (ZMod P)ˣ →* ℂˣ}
    (W : modFormCharSpace 2 ξ) (f : ℍ → ℂ) (F : ℕ → ℂ)
    (hW : ⇑W.val = f * LatticeTheta.unary (A * M))
    (hF : ∀ z : ℍ, HasSum (fun n : ℕ => F n * Function.Periodic.qParam 1 z ^ n) (f z))
    (c : ℕ → K) (hc : ∀ n, Seed.AtUnits S hS v n → κ (c n) = F (A*n))
    (hnz : ∃ n, Seed.AtUnits S hS v n ∧ c n ≠ 0) :
    ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ c p ≠ 0 ∧
      ∀ n, Seed.AtUnits S hS v n → w.valuation K (c n) ≤ w.valuation K (c p)) := by
  obtain ⟨ι, hι⟩ := Aux.embedding_at_two K κ w hw
  obtain ⟨m, hm, hm'⟩ := hnz
  have hne : F (A*m) ≠ 0 := by
    rw [← hc m hm]
    exact fun h => hm' (κ.injective (h.trans (map_zero κ).symm))
  obtain ⟨r, hr, hub, hclass⟩ := exact_prime_transfer ι S h2 hS v hsq hA hAS
    hM h8 hMS hP W f F hW hF ⟨m, hm, hne⟩
  apply hclass.mono
  rintro p _ ⟨hp, hp'⟩
  refine ⟨hp, ?_, fun n hn => (hι _ _).mp ?_⟩
  · intro hzero
    rw [← hc p hp, hzero, map_zero, map_zero, norm_zero] at hp'
    exact hr.ne hp'
  · rw [hc n hn, hc p hp, hp']
    exact hub n hn

#check prime_transfer_at_place
#print axioms prime_transfer_at_place

section
open scoped Classical OrderTate

/-- The seed-to-primes implication independently of the analytic hypotheses.
Only the specific seed needs class data and a lifting hypothesis. The condition
on lifting covers the levels and discriminants in HasLifting. -/
theorem prime_points_from_seed
    {C : CMCollection} {B : ShortCurve} {n M m₀ : ℕ} {δ : ℤ} {ε : ℤˣ}
    (hn : n ≠ 0) (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : n.primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (h : HeegnerPair n δ ((ε : ℤ) * m₀))
    (Y : ClassPoint B δ ((ε : ℤ) * m₀))
    (hC : C B δ ((ε : ℤ) * m₀) Y) (hY : addOrderOf Y.point = 0)
    (lift : ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
      p.Coprime b → p.Coprime n → 3 < p →
      ∃ T : ReductionModel n δ s, HasLifting C Y T) :
    ChebotarevClass fun r => r.Coprime M ∧ localClass M.primeFactors m₀ r ∧
      HeegnerPair n δ ((ε : ℤ) * r) ∧
      ∃ X : ClassPoint B δ ((ε : ℤ) * r), C B δ ((ε : ℤ) * r) X ∧ addOrderOf X.point = 0 :=
  SeedWindow.from_seed (weight_two embedding).attached hn hM h8 hN hc h Y hC hY lift

#check prime_points_from_seed
#print axioms prime_points_from_seed
end

section
open Varying
open scoped Classical WeierstrassCurve

/-- A geometric route to the positive-rank half. The seed includes the
lifting data for both orders of its discriminant factors. Neither an
analytic order nor a rank theorem occurs among the hypotheses. -/
theorem positive_from_one_pair (B : ShortCurve) (h : HasSeed B) :
    PositiveClass B ∧ PrimeProportion (fun p => ∃ hp : p.Prime,
      0 < (B.primeTwist p hp).rank ∨ 0 < (B.negPrimeTwist p hp).rank) := by
  have hp := positive_of_seed (weight_two embedding).attached h
  exact ⟨hp, Varying.proportion hp⟩

/-- A single height test supplies the needed seed, provided that both
orderings are available for the very same class images. -/
theorem positive_from_reversible (C : CMCollection)
    (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor C) (rev : Reversible C)
    (split : Seed.SplitNonvanishing conductor)
    (height : Rankin.HeightFormula conductor C)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    PositiveClass (ShortCurve.ofWeierstrass W) :=
  (positive_from_one_pair _ (one_seed newform reduction rev split height _)).1

/-- Both signed proportions, using only the rank-zero implication
at a nonzero central value. This does not give rank exactly one or
finiteness of the Tate–Shafarevich group. -/
theorem signed_from_rank_zero (C : CMCollection)
    (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor C)
    (split : Seed.SplitNonvanishing conductor)
    (height : Rankin.HeightFormula conductor C)
    (zero : CentralRankZero)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) :=
  signed_of_zero C (weight_two embedding).attached newform reduction split height zero _

#print PrimeTwists.Varying.PositiveClass
#print PrimeTwists.Varying.HasSeed
#print PrimeTwists.Varying.Lifts
#print PrimeTwists.Varying.Reversible
#print PrimeTwists.Varying.CentralRankZero
#check positive_from_one_pair
#check positive_from_reversible
#check signed_from_rank_zero
#print axioms positive_from_one_pair
#print axioms positive_from_reversible
#print axioms signed_from_rank_zero
end

open scoped ENat

/-- The analytic conclusion of the prescribed-unit theorem, independent
of the arithmetic rank and finiteness theorem. -/
theorem prescribed_prime_twists_analytic (C : CMCollection)
    (newform : EllipticModularity conductor)
    (reduction : ReductionInput conductor C)
    (split : Seed.SplitNonvanishing conductor)
    (height : Rankin.HeightFormula conductor C)
    (E : ShortCurve) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w₀ : ℤ) : ℕ∞)) := by
  obtain ⟨w, hw⟩ := newform.signs
  obtain ⟨L, hL, hFE⟩ := hw.modular.exists_L
  obtain ⟨u, hu, hunit⟩ := Seed.exists_padic_representatives S h2 hS v
  obtain ⟨M, a, hM, h8, he, ha, hclass⟩ := Seed.exact_class S h2 hS u hu
  have hneg : (conductor E.negTwist).primeFactors ⊆ M.primeFactors := by
    rw [he]
    intro p hp
    rcases E.negTwist_support hp with rfl | hp'
    · exact h2
    · exact hN hp'
  obtain ⟨P⟩ := PairedFamily.exists hL hFE (hw.modular.rootRule (fun _ => rfl))
    (split.split hw.modular (fun _ => rfl) L hL) E hM h8 (he.symm ▸ hN) hneg ha
  refine ⟨w (E.twist P.m₀ P.m₀_ne), ?_, ?_⟩
  · intro m hm hs hv
    obtain ⟨hc, hl⟩ := (hclass m).mp ((hunit m).mpr hv)
    exact (hw.root_iff _ _).mpr (P.constant_sign hm hs hc hl)
  · apply (P.prime_analytic (weight_two embedding).attached reduction.geometric
      (height.grossZagier hw (fun _ => rfl) L hL)).mono
    rintro p hp ⟨hc, hl, hp', hr⟩
    have hs : w (E.primeTwist p hp') = w (E.twist P.m₀ P.m₀_ne) :=
      P.constant_sign _ hp.squarefree hc hl
    rw [hs] at hr
    exact ⟨(hunit p).mp ((hclass p).mpr ⟨hc, hl⟩), hp', L (E.primeTwist p hp'), hL _, hr⟩

#check prescribed_prime_twists_analytic
#print axioms prescribed_prime_twists_analytic

section
variable (C : CMCollection)
  (newform : EllipticModularity conductor)
  (reduction : ReductionInput conductor C)
  (split : Seed.SplitNonvanishing conductor)
  (height : Rankin.HeightFormula conductor C)
  (low : RankZeroOne)

include newform reduction split height low

/-- Theorem 1.1. The local units are arbitrary. The root number is stated
via the functional equation of the continued Hasse–Weil series. -/
theorem prescribed_prime_twists (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) :=
  Inputs.at_units (C := C) ⟨newform, weight_two embedding, reduction, split, height, low⟩ E S h2 hS hN v

/-- Corollary 1.2. For each rank choose the sign before ranging over
the primes of the witnessing class. -/
theorem fixed_sign_prime_twists (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedClasses (ShortCurve.ofWeierstrass W) :=
  Inputs.signed_classes (C := C) ⟨newform, weight_two embedding, reduction, split, height, low⟩ _

/-- The two positive proportions of Kriz–Li, Conjecture 1.1. -/
theorem signed_prime_twists (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) :=
  conditional_silverman (C := C) ⟨newform, weight_two embedding, reduction, split, height, low⟩ W

#print PrimeTwists.Ranks
#print PrimeTwists.SignedSilverman
#check PrimeTwists.ChebotarevClass.exact_density
#check PrimeTwists.ChebotarevClass.density
#check PrimeTwists.SignedClasses.density
#check prescribed_prime_twists
#check fixed_sign_prime_twists
#check signed_prime_twists
#print axioms prescribed_prime_twists
#print axioms fixed_sign_prime_twists
#print axioms signed_prime_twists

#print axioms PrimeTwists.ChebotarevClass.exact_density
#print axioms PrimeTwists.ChebotarevClass.density
#print axioms PrimeTwists.SignedClasses.density

end

section
open Canonical Varying
open scoped Classical OrderTate

variable {τ : Canonical.Types} {X : Images}

/-- Positive rank from one infinite-order class sum and specialization
of the CM images. The proof constructs the points and chooses the varying factor. -/
theorem positive_from_cm_point {E : ShortCurve} (cm : Elliptic.SpecializationAt E τ X)
    {D d : ℤ} (S : Sheet E D d) (hb : 2 < d.natAbs)
    (hy : addOrderOf (S.value X) = 0) :
    PositiveClass E ∧ PrimeProportion (fun p => ∃ hp : p.Prime,
      0 < (E.primeTwist p hp).rank ∨ 0 < (E.negPrimeTwist p hp).rank) :=
  positive_from_one_pair E (class_seed cm.cm.split cm.cm.reduction S hb hy)

/-- When one knows which projected component has infinite order, the
sign and the prescribed square classes survive the passage to primes. -/
theorem positive_from_component {E : ShortCurve} (cm : Elliptic.SpecializationAt E τ X)
    {D : ℤ} {ε : ℤˣ} {m₀ M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hn : (conductor E).primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (S : Sheet E D ((ε : ℤ) * m₀)) (hy : addOrderOf (S.project X) = 0) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors m₀ p ∧
      ∃ hd : (((ε : ℤ) * (p : ℤ) : ℤ) : ℚ) ≠ 0,
        0 < (E.twist ((ε : ℤ) * (p : ℤ) : ℤ) hd).rank :=
  from_projection (weight_two embedding).attached cm.cm.split cm.cm.reduction hM h8 hn hc S hy

variable (modular : PrimeModularity) (cm : Elliptic.Specialization τ X) (gz : DerivativeLaw X)
include modular cm gz

/-- The positive-rank half, with one use of the height criterion and
no implication from analytic order to arithmetic rank. -/
theorem positive_from_classes (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    PositiveClass (ShortCurve.ofWeierstrass W) := by
  obtain ⟨hn,hb,C,r,rev,hh⟩ := together modular cm.cm.split cm.cm.reduction gz
  exact positive_from_reversible C hn r rev hb hh W

/-- The two signed proportions need only the rank-zero half of the
low-rank theorem. -/
theorem signed_from_classes (zero : CentralRankZero)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) := by
  obtain ⟨hn,hb,C,r,_,hh⟩ := together modular cm.cm.split cm.cm.reduction gz
  exact signed_from_rank_zero C hn r hb hh zero W

/-- The analytic part of Theorem 1.1 with the classical inputs on
individual ideal classes. -/
theorem analytic_from_classes (E : ShortCurve) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w₀ : ℤ) : ℕ∞)) := by
  obtain ⟨hn,hb,C,r,_,hh⟩ := together modular cm.cm.split cm.cm.reduction gz
  exact prescribed_prime_twists_analytic C hn r hb hh E S h2 hS hN v

/-- The full prescribed-unit conclusion including rank equality and
finiteness of the Tate–Shafarevich group. -/
theorem prescribed_from_classes (low : RankZeroOne) (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) := by
  obtain ⟨hn,hb,C,r,_,hh⟩ := together modular cm.cm.split cm.cm.reduction gz
  exact prescribed_prime_twists C hn r hb hh low E S h2 hS hN v

/-- The fixed-sign corollary with the same common geometric and
analytic inputs as the prescribed-unit theorem. -/
theorem fixed_sign_from_classes (low : RankZeroOne)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedClasses (ShortCurve.ofWeierstrass W) := by
  obtain ⟨hn,hb,C,r,_,hh⟩ := together modular cm.cm.split cm.cm.reduction gz
  exact fixed_sign_prime_twists C hn r hb hh low W

/-- Both proportions, expressed solely as counts of primes and ranks
of the point groups of Mathlib's standard quadratic twists. -/
theorem silverman_of_classes (zero : CentralRankZero) (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point = 0 ∨
          Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point = 0)).card : ℝ) ∧
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point ∨
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point)).card : ℝ) :=
  standard_counts W (signed_from_classes modular cm gz zero W)

#print PrimeTwists.Canonical.Images
#print PrimeTwists.Canonical.Types
#print PrimeTwists.Canonical.PrimeModularity
#check PrimeTwists.Moment.nonvanishing
#print axioms PrimeTwists.Moment.nonvanishing
#print PrimeTwists.Elliptic.Specialization
#print PrimeTwists.Elliptic.SpecializationAt
#print PrimeTwists.Elliptic.Reduces
#print PrimeTwists.Elliptic.Evaluates
#print PrimeTwists.Elliptic.Family
#print PrimeTwists.Elliptic.Deuring
#print PrimeTwists.Elliptic.ConnectedSS
#print axioms PrimeTwists.Elliptic.Mass.connected
#print axioms PrimeTwists.Elliptic.Family.deuring
#print axioms PrimeTwists.Elliptic.unique_line
#print axioms PrimeTwists.Elliptic.Deuring.with_level
#print axioms PrimeTwists.Elliptic.Specialization.cm
#print axioms PrimeTwists.Elliptic.SpecializationAt.cm
#print PrimeTwists.Elliptic.CM
#print PrimeTwists.Elliptic.CMAt
#print PrimeTwists.Elliptic.Values
#print PrimeTwists.Elliptic.Specializes
#print PrimeTwists.Elliptic.Lifting
#print PrimeTwists.Elliptic.AtSplit
#print axioms PrimeTwists.Elliptic.tangent_spec
#print axioms PrimeTwists.Elliptic.CM.split
#print axioms PrimeTwists.Elliptic.CM.reduction
#print axioms PrimeTwists.general_twist_elliptic
#print axioms PrimeTwists.general_twist_rank
#print axioms PrimeTwists.standard_counts
#check silverman_of_classes
#print axioms silverman_of_classes
#print PrimeTwists.Canonical.DerivativeLaw
#print PrimeTwists.RankZeroOne
#print axioms PrimeTwists.Canonical.together
#print axioms PrimeTwists.Canonical.levelLabels_bijective
#check positive_from_cm_point
#print axioms positive_from_cm_point
#check positive_from_component
#print axioms positive_from_component
#check positive_from_classes
#print axioms positive_from_classes
#check signed_from_classes
#print axioms signed_from_classes
#check analytic_from_classes
#print axioms analytic_from_classes
#check prescribed_from_classes
#print axioms prescribed_from_classes
#check fixed_sign_from_classes
#print axioms fixed_sign_from_classes
end


section
open Canonical Varying
open scoped Classical WeierstrassCurve

variable {τ : Canonical.Types} {X : Images} {E : ShortCurve} {D d : ℤ}

/-- One pair, two prime classes. Replace either factor, keeping its
sign, prescribed square classes of its magnitude, and arithmetic rank.
The eigenspace bound is an explicit input on the same class images. -/
theorem two_classes_from_one_pair
    (cm : Elliptic.SpecializationAt E τ X) (bound : GenusBound E X)
    (S : Sheet E D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor E).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor E).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (E.twist D hD).rank + (E.twist d hd).rank = 1 ∧
      AtRank E M d (E.twist d hd).rank ∧ AtRank E M' D (E.twist D hD).rank :=
  class_ranks (weight_two embedding).attached cm.cm.split cm.cm.reduction bound S hb hy hD hd
    hM h8 hN hc hM' h8' hN' hc'

/-- Both signed proportions from a single infinite-order class sum,
specialization of the CM images, and the rank bound in its family. -/
theorem signed_from_one_pair
    (cm : Elliptic.SpecializationAt E τ X) (bound : GenusBound E X)
    (S : Sheet E D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0) :
    SignedSilverman E :=
  from_one_class (weight_two embedding).attached cm.cm.split cm.cm.reduction bound S hb hy

#print PrimeTwists.Canonical.GenusBound
#print PrimeTwists.Varying.eigenspace
#print PrimeTwists.Varying.AtRank
#check two_classes_from_one_pair
#check signed_from_one_pair
end

section
open Canonical Eleven
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Worked example with an explicit curve. The conductor, class numbers,
level character, and a rational point of infinite order on the twist
by 17 are proved. Gross's criterion and the geometric and rank inputs
remain hypotheses. -/
theorem level_eleven {X : Images} {τ : Canonical.Types}
    (cm : Elliptic.SpecializationAt E τ X)
    (bound : GenusBound E X) (gross : GrossTest E X) :
    (ChebotarevClass fun p => p % 8 = 1 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (E.primeTwist p hp).rank = 1) ∧
    (ChebotarevClass fun p => p % 8 = 7 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = 0) :=
  Eleven.classes (weight_two embedding).attached cm.cm.split cm.cm.reduction bound gross

#print PrimeTwists.Eleven.E
#print PrimeTwists.Eleven.GrossTest
#print PrimeTwists.Eleven.Fricke
#check level_eleven
#check PrimeTwists.Canonical.bound_of_derivative
#check PrimeTwists.Varying.rank_pair_eq
#print axioms PrimeTwists.Varying.rank_pair_eq
#print axioms PrimeTwists.Canonical.bound_of_derivative
#print axioms PrimeTwists.Verified.two_classes_from_one_pair
#print axioms PrimeTwists.Verified.signed_from_one_pair
#print axioms PrimeTwists.Eleven.classNumber23
#print axioms PrimeTwists.Eleven.real17_class_one
#print axioms PrimeTwists.Eleven.level_genus
#print axioms PrimeTwists.Eleven.conductor11
#print axioms PrimeTwists.Eleven.seventeen
#print axioms PrimeTwists.Eleven.example_seed
#print axioms PrimeTwists.Verified.level_eleven
end

section
open Canonical Varying Elliptic.Specialize
open scoped Classical OrderTate

variable (modular : PrimeModularity) (hz : Elliptic.Specialize.GrossZagier)
include modular hz

/-- The positive-rank assertion without an analytic rank theorem. -/
theorem positive_from_periods (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    PositiveClass (ShortCurve.ofWeierstrass W) := by
  obtain ⟨X,hc,hd⟩ := Elliptic.Specialize.common_images hz
  exact positive_from_classes modular hc hd W

#check positive_from_periods
#print axioms positive_from_periods

/-- Minimal analytic orders in every prescribed unit pattern. -/
theorem analytic_from_periods (E : ShortCurve) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w₀ : ℤ) : ℕ∞)) := by
  obtain ⟨X,hc,hd⟩ := Elliptic.Specialize.common_images hz
  exact analytic_from_classes modular hc hd E S h2 hS hN v

#check analytic_from_periods
#print axioms analytic_from_periods

/-- The analytic order and arithmetic rank use the same primes
and are obtained from the same nontorsion genus sum. -/
theorem ranks_from_periods (E : ShortCurve) (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        ∃ (hp : p.Prime) (f : ℂ → ℂ), Continues (E.primeTwist p hp) f ∧
          analyticOrderAt f 1 = (minimumRank (w₀ : ℤ) : ℕ∞) ∧
          (E.primeTwist p hp).rank = (minimumRank (w₀ : ℤ) : Cardinal) ∧
          Finite (E.primeTwist p hp).model.sha) :=
  ModularMap.ranks_at_units (weight_two embedding).attached modular hz E S h2 hS hN v

#check ranks_from_periods
#print axioms ranks_from_periods


/-- Rank and finiteness at every prime in the same prescribed class. -/
theorem prescribed_from_periods (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) := by
  obtain ⟨w,hw,hr⟩ := ranks_from_periods modular hz E S h2 hS hN v
  refine ⟨w,hw,hr.mono ?_⟩
  rintro p _ ⟨hv,hp,f,hf,h₁,h₂,h₃⟩
  exact ⟨hv,hp,⟨f,hf,h₁⟩,h₂,h₃⟩

#check prescribed_from_periods
#print axioms prescribed_from_periods

/-- The signs are fixed separately for the two rank conclusions. -/
theorem fixed_sign_from_periods
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedClasses (ShortCurve.ofWeierstrass W) := by
  exact ModularMap.signed_classes (weight_two embedding).attached modular hz _

#check fixed_sign_from_periods
#print axioms fixed_sign_from_periods

/-- Theorem 1.1 on the given equation W. The conductor, functional
equation and both ranks are computed there, including all primes. -/
theorem prescribed_equation
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (Equation.level W).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ s : ℤˣ,
      (∀ (m : ℕ), (m : ℚ) ≠ 0 → Squarefree m → Seed.AtUnits S hS v m →
        Equation.Root (W.quadraticTwistOf 0 (-(m : ℚ))) s) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        Equation.Outcome (W.quadraticTwistOf 0 (-(p : ℚ))) (minimumRank (s : ℤ))) :=
  Equation.prescribed W (weight_two embedding).attached modular hz S h2 hS hN v

/-- Corollary 1.2 on the original model. For the class of rank zero
the twist parameter is e*p, where e is the root number of W. For
rank one it is −e*p. Each class gives both ranks and finite Sha. -/
theorem silverman_simultaneous (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ e : ℤˣ, Equation.Root W e ∧
      (ChebotarevClass fun p => Equation.Outcome
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))) 0) ∧
      (ChebotarevClass fun p => Equation.Outcome
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))) 1) :=
  Equation.signed W (weight_two embedding).attached modular hz

/-- A single positive lower bound for the two counts, with the prime
sets allowed to differ and both signs fixed before taking the cutoff. -/
theorem silverman_counted (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (e : ℤˣ) (c : ℝ), Equation.Root W e ∧ 0 < c ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ => Equation.Outcome
          (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))) 0)).card : ℝ) ∧
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ => Equation.Outcome
          (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))) 1)).card : ℝ) := by
  obtain ⟨e,he,h₀,h₁⟩ := silverman_simultaneous modular hz W
  obtain ⟨a,ha,ha'⟩ := h₀.proportion
  obtain ⟨b,hb,hb'⟩ := h₁.proportion
  refine ⟨e,min a b,he,lt_min ha hb,?_⟩
  filter_upwards [ha', hb'] with n h k
  have hn : 0 ≤ (Nat.primeCounting n : ℝ) := Nat.cast_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a b) hn).trans h,
    (mul_le_mul_of_nonneg_right (min_le_right a b) hn).trans k⟩

#print PrimeTwists.Equation.level
#print PrimeTwists.Equation.ExtendsSeries
#print PrimeTwists.Equation.Root
#print PrimeTwists.Equation.Outcome
#check prescribed_equation
#check silverman_simultaneous
#check silverman_counted
#print axioms prescribed_equation
#print axioms silverman_simultaneous
#print axioms silverman_counted

/-- The two positive proportions for arbitrary elliptic curves over ℚ. -/
theorem silverman (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point = 0 ∨
          Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point = 0)).card : ℝ) ∧
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ =>
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (-(p : ℚ))).toAffine.Point ∨
          0 < Module.rank ℤ (W.quadraticTwistOf 0 (p : ℚ)).toAffine.Point)).card : ℝ) := by
  exact standard_counts W (Descent.both_from_periods (weight_two embedding).attached
    modular hz (ShortCurve.ofWeierstrass W))

#check silverman
#print axioms silverman

#print PrimeTwists.Elliptic.Specialize.GrossZagier
#print PrimeTwists.Elliptic.Specialize.ClassDerivative
#print PrimeTwists.Elliptic.Specialize.Presents
#print PrimeTwists.Elliptic.Specialize.Parameter
#print PrimeTwists.Elliptic.Specialize.Covers
#print PrimeTwists.Elliptic.Specialize.Shows
#print PrimeTwists.Elliptic.Specialize.atTriple
#print PrimeTwists.Elliptic.Specialize.tuple
#print PrimeTwists.Elliptic.Specialize.coords
#print axioms PrimeTwists.Elliptic.Family.bounded_j
#print axioms PrimeTwists.Elliptic.Specialize.algebraic_family
#print axioms PrimeTwists.Elliptic.Specialize.Models.analytic
#print axioms PrimeTwists.Elliptic.Specialize.Good.prime_map
#print axioms PrimeTwists.Elliptic.Specialize.Good.agrees
#print axioms PrimeTwists.Elliptic.Specialize.IntegralFamily.fibre
#print axioms PrimeTwists.Elliptic.Specialize.Parameter.make_values
#print axioms PrimeTwists.Elliptic.Specialize.period_hom
#print axioms PrimeTwists.Elliptic.Specialize.spread_cover
#print axioms PrimeTwists.Elliptic.Specialize.specialization
#print axioms PrimeTwists.Elliptic.Specialize.common_images
end

section
open _root_.PrimeTwists.Congruent
open scoped Classical

/-- Positive rank on a Chebotarev set of primes congruent to 5 modulo
eight. This statement uses no modularity, height or rank input for
elliptic curves. -/
theorem positive_five :
    ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      0 < (Congruent.E.primeTwist p hp).rank ∧ 0 < (Congruent.E.negPrimeTwist p hp).rank :=
  Congruent.positive_five (weight_two embedding).attached

/-- The exact rank on the positive-rank class. -/
theorem rank_one_five :
    ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      (Congruent.E.primeTwist p hp).rank = 1 ∧ (Congruent.E.negPrimeTwist p hp).rank = 1 :=
  Congruent.rank_one_five (weight_two embedding).attached

#check rank_one_five
#print axioms rank_one_five

/-- Both proportions for the congruent number curve. -/
theorem congruent_silverman : SignedSilverman Congruent.E :=
  Congruent.signed (weight_two embedding).attached

#check positive_five
#check congruent_silverman
#print PrimeTwists.Congruent.E
#print PrimeTwists.Congruent.param32

end

#print axioms PrimeTwists.Elliptic.Specialize.Parameter.specialize
#print axioms PrimeTwists.Congruent.conductor_eq
#print axioms PrimeTwists.Congruent.tower
#print axioms PrimeTwists.Congruent.param32
#print axioms PrimeTwists.Congruent.pic15
#print axioms PrimeTwists.Congruent.two_cycle
#print axioms PrimeTwists.Congruent.sum15
#print axioms PrimeTwists.Congruent.seed_coordinate
#print axioms PrimeTwists.Congruent.seed_projection
#print axioms PrimeTwists.Congruent.rank_zero_three
#print axioms PrimeTwists.Congruent.both_zero_class
#print axioms PrimeTwists.Congruent.both_zero_proportion
#print axioms PrimeTwists.Verified.positive_five
#print axioms PrimeTwists.Verified.congruent_silverman

section
open scoped Classical

/-- Counts for the literal equation y² = x³ − p² x, with both
progressions visible. The rank-zero statement actually holds on
the whole 3 mod 8 progression. -/
theorem congruent_counts :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ => p % 8 = 3 ∧ Module.rank ℤ
          (⟨0,0,0,-(p : ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0)).card : ℝ) ∧
      c * (Nat.primeCounting n : ℝ) ≤
        (((Nat.primesLE n).filter (fun p : ℕ => p % 8 = 5 ∧ Module.rank ℤ
          (⟨0,0,0,-(p : ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1)).card : ℝ) := by
  have eq (p : ℕ) (hp : p.Prime) :
      (Congruent.E.primeTwist p hp).model = ⟨0,0,0,-(p : ℚ)^2,0⟩ := by
    ext <;> simp [ShortCurve.model, ShortCurve.primeTwist,ShortCurve.twist,Congruent.E]
  have hz : PrimeProportion (fun p => p % 8 = 3 ∧ Module.rank ℤ
      (⟨0,0,0,-(p : ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 0) := by
    apply Congruent.three_class.proportion.mono
    intro p hp h
    exact ⟨h,by rw [← eq p hp]; exact Congruent.rank_zero_three hp h⟩
  have hp : PrimeProportion (fun p => p % 8 = 5 ∧ Module.rank ℤ
      (⟨0,0,0,-(p : ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point = 1) := by
    apply rank_one_five.proportion.mono
    rintro p hp ⟨h,_,hr,_⟩
    exact ⟨h,by rw [← eq p hp]; exact hr⟩
  obtain ⟨a, ha, h₁⟩ := hz
  obtain ⟨b, hb, h₂⟩ := hp
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [h₁, h₂] with n hn hm
  have hnn : 0 ≤ (Nat.primeCounting n : ℝ) := Nat.cast_nonneg _
  unfold primeCount at hn hm
  constructor
  · refine (mul_le_mul_of_nonneg_right (min_le_left a b) hnn).trans ?_
    convert hn using 4
  · refine (mul_le_mul_of_nonneg_right (min_le_right a b) hnn).trans ?_
    convert hm using 4

#check congruent_counts
end

#print axioms PrimeTwists.Verified.congruent_counts

section
open Canonical Varying Elliptic.Specialize
open scoped Classical WeierstrassCurve OrderTate

variable {B : ShortCurve} (P : Parameter B (conductor B)) {D d : ℤ}

/-- A single nontorsion sum for a rational map gives positive rank
for a fixed sign on a prime class. No analytic theorem is used. -/
theorem positive_from_map (S : Sheet B D d)
    (hy : addOrderOf (S.value P.system) = 0) :
    PositiveClass B ∧ PrimeProportion (fun p => ∃ hp : p.Prime,
      0 < (B.primeTwist p hp).rank ∨ 0 < (B.negPrimeTwist p hp).rank) :=
  positive_from_cm_point P.specialize S (by have := S.h.modd.eq; have := S.h.other; omega) hy

/-- When the projection has infinite order, the sign and all
prescribed local square classes are retained. -/
theorem from_map_projection {ε : ℤˣ} {m₀ M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hn : (conductor B).primeFactors ⊆ M.primeFactors) (hc : m₀.Coprime M)
    (S : Sheet B D ((ε : ℤ) * m₀)) (hy : addOrderOf (S.project P.system) = 0) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors m₀ p ∧
      ∃ hd : (((ε : ℤ) * (p : ℤ) : ℤ) : ℚ) ≠ 0,
        0 < (B.twist ((ε : ℤ) * (p : ℤ) : ℤ) hd).rank :=
  positive_from_component P.specialize hM h8 hn hc S hy

/-- Both signed proportions from one nontorsion genus sum.
The map need not be normalized, and the two conclusions require no
outside rank or analytic theorem. -/
theorem signed_from_map
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0) :
    SignedSilverman B :=
  Descent.from_map (weight_two embedding).attached P S hy

/-- Both factors retain their exact ranks on prime classes with
the chosen local signatures. All descent inputs are proved here. -/
theorem two_classes_from_map
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
      AtRank B M d (B.twist d hd).rank ∧ AtRank B M' D (B.twist D hD).rank :=
  two_classes_from_one_pair P.specialize (Descent.genus_bound P (fun _ _ _ _ => by rw [P.system_eq]))
    S (by have := S.h.modd.eq; have := S.h.other; omega) hy hD hd hM h8 hN hc hM' h8' hN' hc'

#check two_classes_from_map
#print axioms two_classes_from_map
#check PrimeTwists.Descent.genus_bound
#print axioms PrimeTwists.Descent.genus_bound
#print axioms PrimeTwists.ModularMap.reflect
#print axioms PrimeTwists.ModularMap.pair_ordinal

/-- The same two classes, with the finiteness statement proved by descent. -/
theorem two_classes_finite_from_map
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
      ShaProof.AtRankFinite B M d (B.twist d hd).rank ∧
      ShaProof.AtRankFinite B M' D (B.twist D hD).rank :=
  ShaProof.class_ranks_finite (weight_two embedding).attached P S
    (by have := S.h.modd.eq; have := S.h.other; omega) hy hD hd hM h8 hN hc hM' h8' hN' hc'

#print PrimeTwists.ShaProof.AtRankFinite
#print PrimeTwists.ShaProof.ShaFinite
#check two_classes_finite_from_map
#print axioms two_classes_finite_from_map
#print axioms PrimeTwists.ShaProof.finite_sheet
#print axioms PrimeTwists.ShaProof.finite_anti
#print axioms PrimeTwists.ShaProof.finite_rational
#print axioms PrimeTwists.ShaProof.stable_bound
#print axioms PrimeTwists.ShaProof.control_fixed
#print axioms PrimeTwists.ShaProof.control_large
#print axioms PrimeTwists.ShaProof.signed_finite_from_map

/-- Once a parameter and a sheet are supplied, infinite order is
equivalent to a finite comparison at two good odd primes. -/
theorem order_comparison (S : Sheet B D d) :
    addOrderOf (S.value P.system) = 0 ↔ Witness.Contrast B (S.value P.system) :=
  Witness.iff_contrast P S

/-- A single two-place comparison suffices for both classes. Here
the twist parameter is e*p for rank zero and its negative for rank one. -/
theorem silverman_from_test
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (h : Witness.Test (ShortCurve.ofWeierstrass W)) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1) :=
  Witness.standard (weight_two embedding).attached W h

/-- One fixed choice of opposite parameter signs with exact ranks. -/
theorem silverman_exact (modular : PrimeModularity)
    (hz : Elliptic.Specialize.GrossZagier)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1) :=
  silverman_from_test W (Witness.test_of_periods modular hz _)

/-- A single reduction of order divisible by four detects infinite order. -/
theorem one_place (S : Sheet B D d) :
    addOrderOf (S.value P.system) = 0 ↔ Witness.Single B (S.value P.system) 2 :=
  Witness.iff_single P S

/-- Without rational two-torsion an even order suffices. -/
theorem one_place_even (S : Sheet B D d) (hn : Witness.NoTwo B) :
    addOrderOf (S.value P.system) = 0 ↔ Witness.Single B (S.value P.system) 1 :=
  Witness.iff_single_noTwo P S hn

/-- Arithmetic conclusion from one rational map and a single observation.
The twist parameter in the convention quadraticTwistOf 0 b is −b. -/
theorem silverman_one_place (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (Q : Parameter (ShortCurve.ofWeierstrass W) (conductor (ShortCurve.ofWeierstrass W)))
    (S : Sheet (ShortCurve.ofWeierstrass W) D d)
    (h : Witness.Single (ShortCurve.ofWeierstrass W) (S.value Q.system) 2 ∨
      Witness.NoTwo (ShortCurve.ofWeierstrass W) ∧
      Witness.Single (ShortCurve.ofWeierstrass W) (S.value Q.system) 1) :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0 ∧
        Finite (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).sha) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1 ∧
        Finite (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).sha) := by
  apply Witness.standard_finite (weight_two embedding).attached W
  rcases h with h | ⟨hn,h⟩
  · exact Witness.single_test Q S h
  · exact Witness.single_test_noTwo Q S hn h

/-- General arithmetic theorem including finiteness on the same classes. -/
theorem silverman_finite (modular : PrimeModularity) (hz : Elliptic.Specialize.GrossZagier)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ e : ℤˣ,
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 0 ∧
        Finite (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))).sha) ∧
      (ChebotarevClass fun p => Module.rank ℤ
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).toAffine.Point = 1 ∧
        Finite (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))).sha) :=
  Witness.standard_finite (weight_two embedding).attached W (Witness.test_of_periods modular hz _)

#check silverman_one_place
#check silverman_finite
#print axioms silverman_one_place
#print axioms silverman_finite
#print PrimeTwists.Witness.NoTwo
#print PrimeTwists.Witness.Single
#check one_place
#check one_place_even
#print axioms one_place
#print axioms one_place_even
#print PrimeTwists.Witness.Contrast
#print PrimeTwists.Witness.Test
#check order_comparison
#check silverman_from_test
#check silverman_exact
#print axioms order_comparison
#print axioms PrimeTwists.Witness.test_of_periods
#print axioms silverman_from_test
#print axioms silverman_exact
#check PrimeTwists.Hecke.trace_law
#print axioms PrimeTwists.Hecke.trace_law
#check PrimeTwists.Descent.signed_of_rows
#print axioms PrimeTwists.Descent.signed_of_rows

#check positive_from_map
#check from_map_projection
#check signed_from_map

end

section
open Canonical Eleven Elliptic.Specialize
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The level-eleven calculation applied to a parametrization satisfying
Gross's test for the twist by 17. -/
theorem eleven_from_map (P : Parameter E (conductor E))
    (gross : GrossTest E P.system) :
    (ChebotarevClass fun p => p % 8 = 1 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (E.primeTwist p hp).rank = 1) ∧
    (ChebotarevClass fun p => p % 8 = 7 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = 0) :=
  level_eleven P.specialize (Descent.genus_bound P (fun _ _ _ _ => by rw [P.system_eq])) gross

#check eleven_from_map
end

#print axioms PrimeTwists.Verified.positive_from_map
#print axioms PrimeTwists.Verified.from_map_projection
#print axioms PrimeTwists.Verified.signed_from_map
#print axioms PrimeTwists.Verified.eleven_from_map

section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The second example needs no height input. The marking on
X₁(11) gives both the map and a finite test of the initial sum. -/
theorem marked_prime_twists :
    (ChebotarevClass fun p => p % 8 = 5 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (Marked11.E.primeTwist p hp).rank = 1) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (Marked11.E.negPrimeTwist p hp).rank = 0) :=
  Marked11.classes (weight_two embedding).attached

/-- Finiteness on the same level-eleven classes as the ranks. -/
theorem eleven_finite :
    (ChebotarevClass fun p => p % 8 = 5 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (Marked11.E.primeTwist p hp).rank = 1 ∧
        Finite (Marked11.E.primeTwist p hp).model.sha) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (Marked11.E.negPrimeTwist p hp).rank = 0 ∧
        Finite (Marked11.E.negPrimeTwist p hp).model.sha) :=
  Marked11.classes_finite (weight_two embedding).attached

/-- The finiteness claim uses a class inside each progression. -/
theorem congruent_finite :
    (ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      (Congruent.E.primeTwist p hp).rank = 1 ∧ (Congruent.E.negPrimeTwist p hp).rank = 1 ∧
      Finite (Congruent.E.primeTwist p hp).model.sha ∧ Finite (Congruent.E.negPrimeTwist p hp).model.sha) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ ∃ hp : p.Prime,
      (Congruent.E.primeTwist p hp).rank = 0 ∧ (Congruent.E.negPrimeTwist p hp).rank = 0 ∧
      Finite (Congruent.E.primeTwist p hp).model.sha ∧ Finite (Congruent.E.negPrimeTwist p hp).model.sha) :=
  Congruent.classes_finite (weight_two embedding).attached

#check eleven_finite
#check congruent_finite
#print axioms eleven_finite
#print axioms congruent_finite
#print PrimeTwists.Marked11.E
#check PrimeTwists.Marked11.parameter
#check PrimeTwists.Marked11.seed
#print axioms PrimeTwists.Marked11.parameter
#print axioms PrimeTwists.Marked11.seed
#check marked_prime_twists
#print axioms marked_prime_twists
end

end PrimeTwists.Verified
