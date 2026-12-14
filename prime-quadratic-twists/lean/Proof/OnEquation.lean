import FCRanks
import SStandardTwist
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny

/-!
# Both ranks and finiteness on the original equations

The analytic function used for a general Weierstrass equation is an entire
continuation of its actual Dirichlet series, including every bad factor.
The same change of variables identifies the conductors, the coefficients,
the rational point groups and finiteness of the Tate–Shafarevich groups.
We keep one prime class per sign throughout all four comparisons.
-/

noncomputable section
namespace PrimeTwists.Equation
open Canonical ComplexAdic TauCeti.Isogeny
open scoped Classical WeierstrassCurve ENat

/-- Conductor of a rational Weierstrass equation via Tate's algorithm. -/
def level (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ := Ideal.absNorm (W.algorithmicConductor ℤ)

/-- Entire continuation with the Dirichlet coefficients of W itself. -/
def ExtendsSeries (W : WeierstrassCurve ℚ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Set.univ ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    LSeriesHasSum (fun n => (W.LFunction n : ℂ)) s (f s)

/-- Root number at the equation's conductor. -/
def Root (W : WeierstrassCurve ℚ) (s : ℤˣ) : Prop :=
  ∃ (_ : W.IsElliptic) (f : ℂ → ℂ), ExtendsSeries W f ∧ FunctionalEquation f (level W) s

/-- The two ranks and the full Tate–Shafarevich group concern the same curve. -/
def Outcome (W : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  W.IsElliptic ∧
  (∃ f, ExtendsSeries W f ∧ analyticOrderAt f 1 = (j : ℕ∞)) ∧
  Module.rank ℤ W.toAffine.Point = (j : Cardinal) ∧ Finite W.sha

private theorem change {W : WeierstrassCurve ℚ} [W.IsElliptic] {E : ShortCurve}
    (D : WeierstrassCurve.VariableChange ℚ) (he : D • W = E.model) :
    level W = conductor E ∧ W.LFunction = E.model.LFunction := by
  refine ⟨?_, (variableChangeIsogeny D he).LFunction_eq⟩
  simp only [level, conductor, ← he, WeierstrassCurve.algorithmicConductor_smul]

private theorem change_series {W : WeierstrassCurve ℚ} {E : ShortCurve}
    (hl : W.LFunction = E.model.LFunction) {f : ℂ → ℂ} (hf : Continues E f) :
    ExtendsSeries W f := by
  unfold ExtendsSeries
  rw [hl]
  exact hf

private theorem change_root {W : WeierstrassCurve ℚ} [W.IsElliptic] {E : ShortCurve}
    (hc : level W = conductor E) (hl : W.LFunction = E.model.LFunction)
    {s : ℤˣ} (hr : HasRootNumber E (conductor E) s) : Root W s := by
  obtain ⟨f,hf,he⟩ := hr
  exact ⟨inferInstance, f, change_series hl hf, hc.symm ▸ he⟩

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

private theorem original :
    level W = conductor (ShortCurve.ofWeierstrass W) ∧
    W.LFunction = (ShortCurve.ofWeierstrass W).model.LFunction :=
  change W.toShortNF (ShortCurve.model_ofWeierstrass W).symm

private theorem twisted (d : ℚ) (hd : d ≠ 0) :
    let _ := general_twist_elliptic W d hd
    level (W.quadraticTwistOf 0 (-d)) = conductor ((ShortCurve.ofWeierstrass W).twist d hd) ∧
    (W.quadraticTwistOf 0 (-d)).LFunction =
      ((ShortCurve.ofWeierstrass W).twist d hd).model.LFunction := by
  have := general_twist_elliptic W d hd
  exact change (generalTwistChange W d) (general_twist_model W d hd)

private theorem outcome_twist (d : ℚ) (hd : d ≠ 0) {j : ℕ}
    (h : Ranks ((ShortCurve.ofWeierstrass W).twist d hd) j) :
    Outcome (W.quadraticTwistOf 0 (-d)) j := by
  obtain ⟨⟨f,hf,ho⟩,hr,hs⟩ := h
  exact ⟨general_twist_elliptic W d hd, ⟨f, change_series (twisted W d hd).2 hf,ho⟩,
    (general_twist_rank W d hd).trans hr, (general_twist_finite_sha W d hd).mpr hs⟩

/-- Theorem 1.1 for any rational Weierstrass equation. Root numbers are
constant on the whole prescribed squarefree family. At prime indices the
prescribed unit condition, analytic rank, algebraic rank and finiteness
hold together on the witnessing class. -/
theorem prescribed (hnf : NewformInput embedding) (modular : PrimeModularity)
    (hz : Elliptic.Specialize.GrossZagier)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (level W).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ s : ℤˣ,
      (∀ (m : ℕ), (m : ℚ) ≠ 0 → Squarefree m → Seed.AtUnits S hS v m →
        Root (W.quadraticTwistOf 0 (-(m : ℚ))) s) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧
        Outcome (W.quadraticTwistOf 0 (-(p : ℚ))) (minimumRank (s : ℤ))) := by
  rw [(original W).1] at hN
  obtain ⟨s,hr,hc⟩ := ModularMap.ranks_at_units hnf modular hz
    (ShortCurve.ofWeierstrass W) S h2 hS hN v
  refine ⟨s,?_,hc.mono ?_⟩
  · intro m hm hsq hu
    have := general_twist_elliptic W m hm
    exact change_root (twisted W m hm).1 (twisted W m hm).2 (hr m hm hsq hu)
  · rintro p hp ⟨hu,_,f,hf,ho,ha,hs⟩
    exact ⟨hu, outcome_twist W p (Nat.cast_ne_zero.mpr hp.ne_zero) ⟨⟨f,hf,ho⟩,ha,hs⟩⟩

/-- Corollary 1.2. The sign of the rank-zero twisting parameter is
the original root number. The rank-one parameter has the other sign.
For the defining equation X² − d the second argument to quadraticTwistOf
is −d. -/
theorem signed (hnf : NewformInput embedding) (modular : PrimeModularity)
    (hz : Elliptic.Specialize.GrossZagier) :
    ∃ e : ℤˣ, Root W e ∧
      (ChebotarevClass fun p => Outcome
        (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))) 0) ∧
      (ChebotarevClass fun p => Outcome
        (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))) 1) := by
  obtain ⟨e,he,hpos,hneg⟩ := ModularMap.opposite_classes hnf modular hz (ShortCurve.ofWeierstrass W)
  have a : ChebotarevClass (fun p =>
      Outcome (W.quadraticTwistOf 0 (-(p : ℚ))) (minimumRank (e : ℤ))) := by
    apply hpos.mono
    rintro p hp ⟨_,h⟩
    exact outcome_twist W p (Nat.cast_ne_zero.mpr hp.ne_zero) h
  have b : ChebotarevClass (fun p =>
      Outcome (W.quadraticTwistOf 0 (p : ℚ)) (minimumRank (-(e : ℤ)))) := by
    apply hneg.mono
    rintro p hp ⟨_,h⟩
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simpa only [neg_neg] using outcome_twist W (-p) (neg_ne_zero.mpr hn) h
  refine ⟨e,change_root (original W).1 (original W).2 he,?_⟩
  rcases Int.units_eq_one_or e with h | h <;>
    simp only [h,Units.val_neg,Units.val_one,minimumRank] at a b ⊢ <;>
    norm_num at a b ⊢
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

#print axioms prescribed
#print axioms signed

end PrimeTwists.Equation
