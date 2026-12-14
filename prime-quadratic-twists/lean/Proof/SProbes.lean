import SBBase

/-!
# Probes on the torsion kernel

On the kernel of the action on prime-power torsion, one value of maximal
order gives an exponent for every value of a test. Control makes the
resulting multiple of the cocycle a coboundary. For a rational division
point, subtracting the correcting torsion point gives a rational point.
-/

noncomputable section
namespace PrimeTwists.ShaProof

open Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {C ℓ j : ℕ}

theorem measure (hp : ℓ.Prime) (h : Control E (ℓ^j) C)
    {z : GQ → Tate.Points E.model} (hz : TestMap E (ℓ^j) 1 z) :
    ∃ g : GQ, Quiet E (ℓ^j) g ∧ ∃ X : Tate.Points E.model, (ℓ^j : ℕ) • X = 0 ∧
      ∀ u, (C * addOrderOf (z g)) • z u = Tate.act E.model u X - X := by
  let P (i : ℕ) := ∃ g : GQ, Quiet E (ℓ^j) g ∧ addOrderOf (z g) = ℓ^i
  have ht (u : GQ) := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hz.torsion u))
  have h₁ : Quiet E (ℓ^j) 1 := fun X _ => WeierstrassCurve.Affine.Point.map_id X
  obtain ⟨r,hr,he⟩ := ht 1
  obtain ⟨g,hg,hord⟩ := Nat.findGreatest_spec (P := P) hr ⟨1,h₁,he⟩
  let d := addOrderOf (z g)
  let Z := fun u : GQ => d • z u
  have hZ : TestMap E (ℓ^j) 1 Z := by
    constructor
    · intro a b
      unfold Z
      rw [hz.cocycle, nsmul_add, map_nsmul, smul_comm d]
    · intro a
      unfold Z
      rw [smul_comm, hz.torsion, nsmul_zero]
  have hquiet (u : GQ) (hu : Quiet E (ℓ^j) u) : Z u = 0 := by
    obtain ⟨s,hs,he'⟩ := ht u
    change addOrderOf (z g) • z u = 0
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord, he']
    exact pow_dvd_pow _ (Nat.le_findGreatest (P := P) hs ⟨u,hu,he'⟩)
  obtain ⟨X,hX,hc⟩ := h Z hZ hquiet
  refine ⟨g,hg,X,hX,fun u => ?_⟩
  rw [mul_smul]
  exact hc u

theorem rational_division (hp : ℓ.Prime) (h : Control E (ℓ^j) C)
    (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (ℓ^j : ℕ) • T = Tate.rational E.model R) :
    ∃ g : GQ, Quiet E (ℓ^j) g ∧ ∃ Q : E.model.toAffine.Point,
      (ℓ^j : ℕ) • Q = (C * addOrderOf (rationalCocycle E T g)) • R := by
  obtain ⟨g,hg,X,hX,hc⟩ := measure hp h (rational_test hT)
  let d := C * addOrderOf (rationalCocycle E T g)
  have hfix (u : GQ) : Tate.act E.model u (d • T - X) = d • T - X := by
    have hu : d • (Tate.act E.model u T - T) = Tate.act E.model u X - X := hc u
    rw [map_sub, map_nsmul, ← sub_eq_zero]
    calc
      _ = d • (Tate.act E.model u T - T) - (Tate.act E.model u X - X) := by
        rw [nsmul_sub]
        abel
      _ = 0 := by rw [hu, sub_self]
  obtain ⟨Q,hQ⟩ := Tate.rational_of_fixed E.model _ hfix
  refine ⟨g,hg,Q,Tate.rational_injective E.model ?_⟩
  rw [map_nsmul, map_nsmul, hQ, nsmul_sub, hX, sub_zero, smul_comm, hT]

theorem rational_measure (hp : ℓ.Prime) (h : Control E (ℓ^j) C)
    (R : E.model.toAffine.Point) (T : Tate.Points E.model)
    (hT : (ℓ^j : ℕ) • T = Tate.rational E.model R) (θ : E.model.toAffine.Point →+ ℤ) :
    ∃ g : GQ, Quiet E (ℓ^j) g ∧
      ℓ^j ∣ C * (θ R).natAbs * addOrderOf (rationalCocycle E T g) := by
  obtain ⟨g,hg,Q,hQ⟩ := rational_division hp h R T hT
  refine ⟨g,hg,?_⟩
  have he := congrArg (fun X => (θ X).natAbs) hQ
  simp only [map_nsmul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at he
  rw [mul_right_comm, ← he]
  exact dvd_mul_right _ _

#print axioms measure
#print axioms rational_division
#print axioms rational_measure

end PrimeTwists.ShaProof
