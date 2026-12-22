import JacobianValue
import JacobianSmooth
import LocalLiftRoot
import LocalMass
import GlueAction

/-! # Analytic sections of soluble orbits at a fixed scale -/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Orbit Jacobian LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

def params (a : Y K) : Data K :=
  let b := scale 4 a
  (b 0,b 1,b 2,b 3)

def modelAt (a : Y K) : WeierstrassCurve K :=
  weier (scale 4 a 0) (scale 4 a 1) (scale 4 a 2) (scale 4 a 3)

def Good (a : Y K) : Prop := (modelAt a).Δ ≠ 0 ∧ scale 4 a 2 + 2*scale 4 a 3 ≠ 0

structure Patch (K : Type) [NontriviallyNormedField K] where
  n : ℕ
  e : ℕ
  σ : Fin n → Y K → V K

namespace Patch
variable (P : Patch K)

def rep (i : Fin P.n) (a : Y K) : Mat K := pack.symm (P.σ i a)

def Covers (a : Y K) : Prop :=
  ∀ B : Mat K, invariant (pack B) = scale 4 a → Soluble B →
    ∃! i, ∃ g : G K, g • P.rep i a = B

structure At (a : Y K) : Prop where
  good : Good a
  analytic : ∀ i, AnalyticAt K (P.σ i) a
  regular : ∀ i, Regular (P.rep i a)
  he : ∀ i, ∀ᶠ b in 𝓝 a, invariant (P.σ i b) = scale 4 b
  soluble : ∀ i, Soluble (P.rep i a)
  cover : P.Covers a
  stab : ∀ i, Nat.card ↥(MulAction.stabilizer (G K) (P.rep i a)) = P.e

end Patch

structure Family (K : Type) [NontriviallyNormedField K] where
  region : ℕ → Set (Y K)
  patch : ℕ → Patch K

namespace Family
variable (D : Family K)

structure Partitions (s : Set (Y K)) : Prop where
  sound : ∀ j, ∀ a ∈ D.region j, (D.patch j).At a
  union : (⋃ j, D.region j) = s
  disj : Pairwise (Function.onFun Disjoint D.region)
  npos : ∀ j, 0 < (D.patch j).n
  epos : ∀ j, 0 < (D.patch j).e

structure Real (D : Family ℝ) : Prop extends D.Partitions {a | Good a} where
  measurable : ∀ j, MeasurableSet (D.region j)
  order : ∀ j, (D.patch j).e = 2 * (D.patch j).n

variable {p : ℕ} [Fact p.Prime]
structure Padic (D : Family ℚ_[p]) : Prop extends D.Partitions {a | Good a ∧ ∀ i, ‖a i‖ ≤ 1} where
  clopen : ∀ j, IsClopen (D.region j)
  order : ∀ j, (D.patch j).n = (if p=2 then 2 else 1) * (D.patch j).e
  integral : ∀ j, ∀ i, ∀ a ∈ D.region j, LocalLift.integral ((D.patch j).rep i a)
  choices : ∀ j, ∀ i, ∀ a ∈ D.region j, ∀ b ∈ D.region j,
    Glue.choices ((D.patch j).rep i a) = Glue.choices ((D.patch j).rep i b)
  root : ∀ j, ∀ i, ∀ a ∈ D.region j, ∀ b ∈ D.region j,
    HasRoot ((D.patch j).rep i a) ↔ HasRoot ((D.patch j).rep i b)

end Family
end TwoMarked.SectionAtlas

