import XSeed
import KDSeed

/-!
# Two classes without rational two-torsion

The rational point on the twist by 13 determines which factor gives
rank one. The discriminant of the packet is −39.
-/
noncomputable section
namespace PrimeTwists.Marked11
open Varying Canonical ComplexAdic Elliptic.Specialize
open scoped Classical WeierstrassCurve

local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem classes (hnf : NewformInput embedding) :
    (ChebotarevClass fun p => p % 8 = 5 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (E.primeTwist p hp).rank = 1) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = 0) := by
  have split := parameter.specialize.cm.split
  have inert := parameter.specialize.cm.reduction
  have bound : GenusBound E parameter.system := Descent.genus_bound parameter
    (fun _ _ _ _ => by rw [parameter.system_eq])
  obtain ⟨S,hy⟩ := seed
  have hN : (conductor E).primeFactors ⊆ Nat.primeFactors 88 := by
    rw [conductor_eq]
    exact Nat.primeFactors_mono (by decide) (by decide)
  obtain ⟨he,h₁,h₀⟩ := class_ranks hnf split inert bound S (by decide) hy (by norm_num)
    (by norm_num) (by decide) (by decide) hN (by decide) (by decide) (by decide) hN (by decide)
  obtain ⟨ha,hb⟩ := (alternatives he).resolve_right (by
    rintro ⟨_,h⟩
    have hx := rank13.ne'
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


#print axioms classes
end PrimeTwists.Marked11
