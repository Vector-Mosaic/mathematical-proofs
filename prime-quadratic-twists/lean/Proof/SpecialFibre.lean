import OrderMetric
import ClassReduction

/-!
# One special fibre for all the fundamental discriminants

The supersingular data at a place consist of a finite set, the
endomorphism orders with their degree and Tate actions, the differential
and cyclic subgroup actions, and the points of the reduced target.
The construction of the reduction model is internal to the proof.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical WeierstrassCurve OrderTate
open CMWindow
variable {B : ShortCurve} {p : ℕ} [hp : Fact p.Prime] {s : Fibre B p}
    {D d : ℤ} {n : ℕ} {X : Images}

structure SpecialFibre (n : ℕ) (s : Fibre B p) where
  I : Type
  [fin : Fintype I]
  i₀ : I
  endo : I → Order (2*n*p)
  tangent : ∀ i, (endo i).R →+* s.field
  subgroup : ∀ i, (endo i).R →+* ZMod n
  image : I → s.small

attribute [instance] SpecialFibre.fin

theorem away {a b : ℕ} (hc : a.Coprime b) (j : ↥a.primeFactors) : ¬ j.val ∣ b := by
  have h := Nat.mem_primeFactors.mp j.property
  intro hd
  have hm := Nat.dvd_gcd h.2.1 hd
  rw [hc.gcd_eq_one] at hm
  exact h.1.not_dvd_one hm

namespace SpecialFibre
variable (P : SpecialFibre n s) (h3 : 3 < p) (hn : n ≠ 0)
    (hd : D.natAbs.Coprime (2*n*p))

def model : ReductionModel n D s where
  level_ne := hn
  I := P.I
  i₀ := P.i₀
  A i := (P.endo i).lattice h3 (P.tangent i)
  norm i := (P.endo i).gram h3 (P.tangent i) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  localAction i := ⟨P.tangent i, fun j => ((Pi.evalRingHom
    (fun k => ZMod (Level.modulus n k)) j).comp (levelCRT hn).toRingHom).comp (P.subgroup i)⟩
  tate i j := (P.endo i).action h3 (P.tangent i) j.val (away hd j)
  point := P.image

end SpecialFibre

/-- The geometric statements: an oriented CM parameterization, with
its specialization and maps on torsion, in the one special fibre.
The excluded primes here may depend on the curve, before either
discriminant factor or any choice of integral representatives. -/
def GeometryAt (B : ShortCurve) (X : Images) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → p.Coprime (conductor B) → ∀ h3 : 3 < p,
    ∃ P : SpecialFibre (conductor B) s, ∀ (D : ℤ)
      (hd : D.natAbs.Coprime (2 * conductor B * p)) (m : ℕ) (d : ℤ),
      d.natAbs = m → HeegnerPair (conductor B) D d → legendreSym p (disc D m) = -1 →
      ∀ (H : Fundamental D m) (F : Domain), NumberField.discr F.K = D*d →
        Nonempty (Correspondence X (P.model h3 (conductor_ne B) hd) H F)

abbrev Geometry (X : Images) : Prop := ∀ B, GeometryAt B X

theorem GeometryAt.lifts (g : GeometryAt B X) : LiftAt B X := by
  rintro D ⟨d,h⟩
  obtain ⟨b,hb,hb'⟩ := g
  refine ⟨b * D.natAbs, mul_ne_zero hb (Int.natAbs_ne_zero.mpr h.fixed.ne_zero), ?_⟩
  intro p hp s hc hn h3
  obtain ⟨hc,hp'⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨P,hP⟩ := hb' p s hc hn h3
  have ho : D.natAbs.Coprime 2 := by
    rw [Nat.coprime_two_right, Int.natAbs_odd, Int.odd_iff]
    have hD := h.modD.eq
    omega
  have hd := (ho.mul_right (Rankin.coprime h (conductor_ne B)).1).mul_right hp'.symm
  exact ⟨_, hP D hd⟩

theorem Geometry.lifts (g : Geometry X) : LiftLaw X := fun B => (g B).lifts

theorem reduction_of_geometry (a : Artin X) (g : Geometry X) :
    ReductionInput conductor (collection X) :=
  reduction a g.lifts

#print axioms SpecialFibre.model
#print axioms Geometry.lifts
#print axioms reduction_of_geometry
end PrimeTwists.Canonical
