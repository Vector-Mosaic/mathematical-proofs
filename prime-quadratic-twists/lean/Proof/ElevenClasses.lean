import SinglePair
import GrossEleven
import ConductorEleven
import PointSeventeen

/-!
# Signed prime twists of the level-eleven curve

Use the explicit nontorsion point to decide which factor of the
discriminant supplies rank one. Neither the Fricke action nor an
assumption on the rank of the twist by −23 is needed for this proof.
-/

noncomputable section
namespace PrimeTwists.Eleven
open Varying Canonical ComplexAdic
open scoped Classical WeierstrassCurve

theorem seventeen : 0 < (E.twist 17 (by norm_num)).rank := rank17 rfl rfl

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem classes {X : Images} {τ : Types} (hnf : NewformInput embedding)
    (split : FrobeniusAt E X) (inert : ReductionAt E τ X)
    (bound : GenusBound E X) (gross : GrossTest E X) :
    (ChebotarevClass fun p => p % 8 = 1 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (E.primeTwist p hp).rank = 1) ∧
    (ChebotarevClass fun p => p % 8 = 7 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = 0) := by
  obtain ⟨S,hy⟩ := example_value conductor11 gross
  have hN : (conductor E).primeFactors ⊆ Nat.primeFactors 88 := by
    rw [conductor11]
    exact Nat.primeFactors_mono (by decide) (by decide)
  obtain ⟨he,h₁,h₀⟩ := class_ranks hnf split inert bound S (by decide) hy (by norm_num)
    (by norm_num) (by decide) (by decide) hN (by decide) (by decide) (by decide) hN (by decide)
  obtain ⟨ha,hb⟩ := (alternatives he).resolve_right (by
    rintro ⟨_,h⟩
    have hx := seventeen.ne'
    exact hx (by simpa using h))
  rw [hb] at h₁
  rw [ha] at h₀
  have h11 : Nat.Prime 11 := by decide
  have h11' : 11 ∈ Nat.primeFactors 88 := Nat.mem_primeFactors.mpr ⟨h11,by decide,by decide⟩
  constructor
  · apply h₁.mono
    rintro p _ ⟨_,⟨hp,hl⟩,q,hr⟩
    have hv := hl 11 h11' h11
    refine ⟨?_,?_,q,by simpa using hr⟩
    · have := hp.eq
      norm_num at this
      omega
    · norm_num at hv
      exact hv
  · apply h₀.mono
    rintro p _ ⟨_,⟨hp,hl⟩,q,hr⟩
    have hv := hl 11 h11' h11
    refine ⟨?_,?_,q,by simpa using hr⟩
    · have := hp.eq
      norm_num at this
      omega
    · norm_num at hv
      exact hv

#print axioms seventeen
#print axioms classes
end PrimeTwists.Eleven
