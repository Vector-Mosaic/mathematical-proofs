import XCycles
import XMapBase

/-!
# The good fibre at the chosen prime

The short equation used for the calculation has integral coefficients
and discriminant prime to 103.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors

open TateReduction

def fibre103 : Fibre E 103 := by
  let v := valuation 103
  let C : WeierstrassCurve v.valuationSubring := ⟨0,0,0,-432,8208⟩
  have heq : C.map (algebraMap v.valuationSubring Tate.K) = E.model⁄Tate.K := by
    rw [← base_eq]
    apply WeierstrassCurve.ext <;>
      simp only [C,base, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_neg, map_zero, map_ofNat]
  letI : IsIntegral v.valuationSubring (E.model⁄Tate.K) := ⟨C, heq.symm⟩
  have hc : (integralModel v.valuationSubring (E.model⁄Tate.K)).IsElliptic := by
    rw [isElliptic_iff, (Valuation.valuationSubring.integers v).isUnit_iff_valuation_eq_one,
      integralModel_Δ_eq, ← base_eq Tate.K]
    have d : (base Tate.K).Δ = ((-23944605696:ℤ) : Tate.K) := by
      norm_num [base,Δ,b₂,b₄,b₆,b₈]
    rw [d]
    exact Tate.int_unit_of_coprime v (valuation_prime 103) (by decide)
  have he := Tate.reducedEquation_isElliptic (p:=103) v E.model
  exact { odd := by decide, Γ := (place 103).ValueGroup, v := v
          above := valuation_prime 103, congr := valuation_frob 103
          integral := inferInstance, good := hc, C := Tate.reducedEquation E.model 103,
          elliptic := he, eqn := Tate.residue_integralModel v E.model }

#print axioms fibre103
end PrimeTwists.Marked11
