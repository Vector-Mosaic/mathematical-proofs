import Verified

/-!
# Read the statement without the project's rank or density abbreviations

Run `lake env lean Check.lean` after building `+Verified:olean`.
The three examples are type checks on already proved results. In each
conclusion, all notation comes from Lean, Mathlib or the pinned TauCeti
library. The first proof takes two additional mathematical hypotheses.
The last two proofs take neither. Compare their types, in addition to
reading the axiom reports.
-/

noncomputable section
open scoped Classical WeierstrassCurve ENat

#print PrimeTwists.Canonical.PrimeModularity
#print PrimeTwists.Elliptic.Specialize.GrossZagier
#print PrimeTwists.Elliptic.Specialize.ClassDerivative

/-- Use the coefficients of the actual curve, including the bad factors. -/
private def series (E : WeierstrassCurve ℚ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Set.univ ∧ ∃ a : ℝ, ∀ s : ℂ, a < s.re →
    LSeriesHasSum (fun n => (E.LFunction n : ℂ)) s (f s)

private def completion (N : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) ^ (s - 1) * Complex.Gamma s * f s

private def result (E : WeierstrassCurve ℚ) (j : ℕ) : Prop :=
  E.IsElliptic ∧
  (∃ f, series E f ∧ analyticOrderAt f 1 = (j : ℕ∞)) ∧
  Module.rank ℤ E.toAffine.Point = (j : Cardinal) ∧ Finite E.sha

-- Twisting by t uses the polynomial X² − t, hence arguments 0, −t.
-- A single sign e and constant c work for every sufficiently large cutoff n.
example (modularity : PrimeTwists.Canonical.PrimeModularity)
    (height : PrimeTwists.Elliptic.Specialize.GrossZagier)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (e : ℤˣ) (c : ℝ),
      (∃ (_ : W.IsElliptic) (f : ℂ → ℂ), series W f ∧
        let N := Ideal.absNorm (W.algorithmicConductor ℤ)
        0 < N ∧ ∀ s : ℂ, 0 < s.re → s.re < 2 →
          completion N f s = ((e : ℤ) : ℂ) * completion N f (2 - s)) ∧
      0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        c * (Nat.primeCounting n : ℝ) ≤
          (((Nat.primesLE n).filter (fun p : ℕ => result
            (W.quadraticTwistOf 0 (-((e : ℤ) : ℚ) * (p : ℚ))) 0)).card : ℝ) ∧
        c * (Nat.primeCounting n : ℝ) ≤
          (((Nat.primesLE n).filter (fun p : ℕ => result
            (W.quadraticTwistOf 0 (((e : ℤ) : ℚ) * (p : ℚ))) 1)).card : ℝ) :=
  PrimeTwists.Verified.silverman_counted modularity height W

#print axioms PrimeTwists.Verified.silverman_counted

private def positive (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    c * (Nat.primeCounting n : ℝ) ≤ (((Nat.primesLE n).filter P).card : ℝ)

private def arithmetic (E : WeierstrassCurve ℚ) (j : Cardinal) : Prop :=
  Module.rank ℤ E.toAffine.Point = j ∧ Finite E.sha

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- For level 11 use the literal equations of the two twists.
-- The rank-one parameter is p, the rank-zero parameter is −p.
example :
    (positive fun p => p % 8 = 5 ∧ legendreSym 11 p = -1 ∧
      arithmetic ⟨0,0,0,(p : ℚ)^2 * (-432),(p : ℚ)^3 * 8208⟩ 1) ∧
    (positive fun p => p % 8 = 3 ∧ legendreSym 11 p = 1 ∧
      arithmetic ⟨0,0,0,(-(p : ℚ))^2 * (-432),(-(p : ℚ))^3 * 8208⟩ 0) := by
  obtain ⟨a,b⟩ := PrimeTwists.Verified.eleven_finite
  constructor
  · apply a.proportion.mono
    rintro p hp ⟨h,l,_,r,f⟩
    exact ⟨h,l,r,f⟩
  · apply b.proportion.mono
    rintro p hp ⟨h,l,_,r,f⟩
    exact ⟨h,l,r,f⟩

#print axioms PrimeTwists.Verified.eleven_finite

-- Level 32. The signed twists have the same short equation.
example :
    (positive fun p => p % 8 = 5 ∧ arithmetic ⟨0,0,0,-(p : ℚ)^2,0⟩ 1) ∧
    (positive fun p => p % 8 = 3 ∧ arithmetic ⟨0,0,0,-(p : ℚ)^2,0⟩ 0) := by
  have eq (p : ℕ) (hp : p.Prime) :
      (PrimeTwists.Congruent.E.primeTwist p hp).model = ⟨0,0,0,-(p : ℚ)^2,0⟩ := by
    ext <;> simp [PrimeTwists.ShortCurve.model, PrimeTwists.ShortCurve.primeTwist,
      PrimeTwists.ShortCurve.twist, PrimeTwists.Congruent.E]
  obtain ⟨a,b⟩ := PrimeTwists.Verified.congruent_finite
  constructor
  · apply a.proportion.mono
    rintro p hp ⟨h,_,r,_,f,_⟩
    exact ⟨h, by rw [← eq p hp]; exact ⟨r,f⟩⟩
  · apply b.proportion.mono
    rintro p hp ⟨h,_,r,_,f,_⟩
    exact ⟨h, by rw [← eq p hp]; exact ⟨r,f⟩⟩

#print axioms PrimeTwists.Verified.congruent_finite
