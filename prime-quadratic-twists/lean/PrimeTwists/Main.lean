module

public import PrimeTwists.RankinHeight
public import PrimeTwists.FrickeSign
public import PrimeTwists.PrimeSeed
public import PrimeTwists.RootFormula
public import PrimeTwists.NegTwistSupport
public import PrimeTwists.PrescriptionCRT
public import PrimeTwists.LocalSquare
public import PrimeTwists.ClassDensity
public import PrimeTwists.CMReduction
public import PrimeTwists.Deligne

@[expose] public section

/-!
# Conditional theorem for prescribed prime twists

The six entries in Inputs are hypotheses. In particular, ReductionInput
concerns an order model and an unordered CM lifting correspondence.
The checked implication does not assert their existence.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve
open ComplexAdic TauCeti

/-- The level is fixed by the curve via Tate's algorithm. -/
def conductor (E : ShortCurve) : ℕ := Ideal.absNorm (E.model.algorithmicConductor ℤ)

/-- The low analytic rank theorem for a single rational elliptic curve. -/
def RankZeroOne : Prop :=
  ∀ (E : ShortCurve) (f : ℂ → ℂ), Continues E f → ∀ j : ℕ, j ≤ 1 →
    analyticOrderAt f 1 = (j : ℕ∞) →
    Module.finrank ℤ E.model.toAffine.Point = j ∧ Finite E.model.sha

/-- External inputs. The signs, the continuations and their functional
equations are constructed using the first field. -/
structure Inputs (C : CMCollection) : Prop where
  newform : EllipticModularity conductor
  deligne : Deligne embedding
  reduction : ReductionInput conductor C
  split : Seed.SplitNonvanishing conductor
  height : Rankin.HeightFormula conductor C
  low : RankZeroOne

/-- A single root number for all squarefree members, and all three
arithmetic conclusions on a class of primes with the given local data. -/
def PrescribedRanks (E : ShortCurve) (w : ShortCurve → ℤˣ)
    (S : Finset ℕ) (u : ℕ → ℕ) : Prop :=
  ∃ w₀ : ℤˣ,
    (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.Prescribed S u m →
      w (E.twist m hm) = w₀) ∧
    ChebotarevClass (fun p => Seed.Prescribed S u p ∧ ∃ hp : p.Prime,
      Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ)))

/-- A choice of the twisting sign for each rank, made before choosing
the primes. The two prime classes may be different. -/
def SignedClasses (E : ShortCurve) : Prop :=
  ∀ j : ℕ, j ≤ 1 →
    ChebotarevClass (fun p => ∃ hp : p.Prime, Ranks (E.primeTwist p hp) j) ∨
    ChebotarevClass (fun p => ∃ hp : p.Prime, Ranks (E.negPrimeTwist p hp) j)

variable {w : ShortCurve → ℤˣ} {C : CMCollection}

namespace Inputs

variable (h : Inputs C) (E : ShortCurve)

/-- Choose signs from the Fricke operators. The choice is unique by the
functional equation and nonvanishing of the L-function as a function. -/
def sign : ShortCurve → ℤˣ := h.newform.signs.choose

theorem signedModularity : ClassicalModularity conductor h.sign :=
  h.newform.signs.choose_spec


include h in
theorem paired {M : ℕ} {a : ℤ} (hM : M ≠ 0) (h8 : 8 ∣ M)
    (hN : (conductor E).primeFactors ⊆ M.primeFactors) (ha : IsCoprime a (M : ℤ)) :
    ∃ L, Nonempty (PairedFamily conductor h.sign L E M a) := by
  obtain ⟨L,hL,hFE⟩ := h.signedModularity.modular.exists_L
  have hneg : (conductor E.negTwist).primeFactors ⊆ M.primeFactors := by
    intro p hp
    rcases E.negTwist_support hp with rfl | h'
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 8) h8, hM⟩
    · exact hN h'
  exact ⟨L,PairedFamily.exists hL hFE (h.signedModularity.modular.rootRule (fun _ => rfl))
    (h.split.split h.signedModularity.modular (fun _ => rfl) L hL) E hM h8 hN hneg ha⟩

include h in
/-- Main theorem, with independently supplied local unit representatives
and only the bad primes of the original curve required besides two. -/
theorem prescribed (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) :
    PrescribedRanks E h.sign S u := by
  obtain ⟨M,a,hM,h8,he,ha,hiff⟩ := Seed.exact_class S h2 hS u hu
  obtain ⟨L,⟨P⟩⟩ := h.paired E hM h8 (he.symm ▸ hN) ha
  refine ⟨h.sign (E.twist P.m₀ P.m₀_ne), ?_, ?_⟩
  · intro m hm hs hm'
    obtain ⟨hc,hl⟩ := (hiff m).mp hm'
    exact P.constant_sign hm hs hc hl
  · apply (P.prime_ranks h.deligne.attached h.reduction.geometric
      (h.height.grossZagier h.signedModularity (fun _ => rfl) L P.hL) (fun _ => h.low _ _)).mono
    rintro p hp ⟨hc,hl,hp',hr⟩
    have he' : h.sign (E.primeTwist p hp') = h.sign (E.twist P.m₀ P.m₀_ne) :=
      P.constant_sign _ hp.squarefree hc hl
    rw [he'] at hr
    exact ⟨(hiff p).mpr ⟨hc,hl⟩,hp',hr⟩

include h in
/-- The local formulation directly in terms of arbitrary p-adic units.
The twisting parameter lies in the specified unit square class at each
prime, with no simultaneous choice of representatives required as input. -/
theorem at_units (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) := by
  obtain ⟨u,hu,he⟩ := Seed.exists_padic_representatives S h2 hS v
  obtain ⟨w₀,hw,hp⟩ := h.prescribed E S h2 hS hN u hu
  refine ⟨w₀, fun m hm hs hlocal => (h.signedModularity.root_iff _ _).mpr (hw m hm hs ((he m).mpr hlocal)), ?_⟩
  exact hp.mono fun p _ hpr => ⟨(he p).mp hpr.1, hpr.2⟩

include h in
theorem local_ranks {M : ℕ} {a : ℤ} (hM : M ≠ 0) (h8 : 8 ∣ M)
    (hN : (conductor E).primeFactors ⊆ M.primeFactors) (ha : IsCoprime a (M : ℤ)) :
    ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors a p ∧
      ∃ hp : p.Prime, Ranks (E.primeTwist p hp) (minimumRank (h.sign (E.primeTwist p hp) : ℤ)) := by
  obtain ⟨L,⟨P⟩⟩ := h.paired E hM h8 hN ha
  exact P.prime_ranks h.deligne.attached h.reduction.geometric
      (h.height.grossZagier h.signedModularity (fun _ => rfl) L P.hL) (fun _ => h.low _ _)

include h in
theorem opposite :
    (ChebotarevClass fun p => ∃ hp : p.Prime, Ranks (E.primeTwist p hp) (minimumRank (h.sign E : ℤ))) ∧
    (ChebotarevClass fun p => ∃ hp : p.Prime,
      Ranks (E.negPrimeTwist p hp) (minimumRank (-(h.sign E : ℤ)))) := by
  have hE := (h.signedModularity.modular E).choose
  have hn := (h.signedModularity.modular E.negTwist).choose
  let M := 8 * conductor E * conductor E.negTwist
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hE.out) hn.out
  have h8 : 8 ∣ M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hN := Nat.primeFactors_mono
    (dvd_mul_of_dvd_left (dvd_mul_left (conductor E) 8) (conductor E.negTwist)) hM
  have hneg := Nat.primeFactors_mono (dvd_mul_left (conductor E.negTwist) (8 * conductor E)) hM
  have hr := (h.signedModularity.modular.rootRule (fun _ => rfl) E).restrict
  constructor
  · apply (h.local_ranks E hM h8 hN (a:=1) ⟨1,0,by simp⟩).mono
    rintro p hp ⟨_,hl,hp',hra⟩
    rw [hr.positive hN p hp hl] at hra
    exact ⟨hp',hra⟩
  · apply (h.local_ranks E.negTwist hM h8 hneg (a:= -1) ⟨-1,0,by simp⟩).mono
    rintro p hp ⟨_,hl,hp',hra⟩
    rw [hr.negative hN p hp hl, E.negTwist_primeTwist] at hra
    exact ⟨hp',hra⟩

include h in
theorem signed_classes : SignedClasses E := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := h.opposite E
  rcases Int.units_eq_one_or (h.sign E) with he | he <;>
    interval_cases j <;> simp only [he,Units.val_neg,Units.val_one,minimumRank] at h₁ h₂ <;>
    norm_num at h₁ h₂ <;> first | exact .inl h₁ | exact .inr h₂

end Inputs

theorem SignedClasses.fixed {E : ShortCurve} (h : SignedClasses E) : FixedSignRanks E := by
  intro j hj
  rcases h j hj with h' | h'
  · exact .inl (h'.proportion.mono (fun _ _ ⟨hp,hr⟩ => ⟨hp,hr.2.1⟩))
  · exact .inr (h'.proportion.mono (fun _ _ ⟨hp,hr⟩ => ⟨hp,hr.2.1⟩))

/-- Natural density for the actual witnessing subset. -/
theorem SignedClasses.density {E : ShortCurve} (h : SignedClasses E)
    (j : ℕ) (hj : j ≤ 1) :
    PositiveDensitySubset (fun p => ∃ hp : p.Prime, Ranks (E.primeTwist p hp) j) ∨
    PositiveDensitySubset (fun p => ∃ hp : p.Prime, Ranks (E.negPrimeTwist p hp) j) :=
  (h j hj).imp ChebotarevClass.density ChebotarevClass.density

theorem PrescribedRanks.density {E : ShortCurve} {S : Finset ℕ} {u : ℕ → ℕ}
    (h : PrescribedRanks E w S u) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.Prescribed S u m →
        w (E.twist m hm) = w₀) ∧
      PositiveDensitySubset (fun p => Seed.Prescribed S u p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) := by
  obtain ⟨w₀,hw,hp⟩ := h
  exact ⟨w₀,hw,hp.density⟩

/-- The signed Silverman conclusion for any nonsingular rational model,
relative to the stated inputs. -/
theorem conditional_silverman (h : Inputs C)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) :=
  signed_of_fixed_sign _ (h.signed_classes _).fixed

#print axioms Inputs.prescribed
#print axioms Inputs.at_units
#print axioms Inputs.opposite
#print axioms Inputs.signed_classes
#print axioms PrescribedRanks.density
#print axioms SignedClasses.density
#print axioms conditional_silverman
end PrimeTwists
