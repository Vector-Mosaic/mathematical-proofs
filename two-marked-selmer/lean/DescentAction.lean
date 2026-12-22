import DescentOrbits
import DescentGeometric
import GlueFixed
import QuarticTensorMap

/-!
# Descent on the marked hypercube representation

The stabilizer data required below are an explicit equivariant map from
the two-torsion into the effective matrix group and its four elementary
properties. The actions on coefficients, points and tensors are fixed.
-/
noncomputable section
open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine
namespace TwoMarked.Selmer.Descent

variable {x : Label}

def torsionMap (x : Label) (σ : G) : torsion x →+ torsion x :=
  ((act x σ).comp (torsion x).subtype).codRestrict _ fun T => by
    change act x σ T.val + act x σ T.val = 0
    rw [← map_add,show T.val+T.val=0 from T.property,map_zero]

theorem act_one (P : Points x K) : act x 1 P = P := by
  rcases P with _|⟨a,b,h⟩ <;> rfl

theorem torsion_inv (x : Label) (σ : G) (T : torsion x) :
    torsionMap x σ⁻¹ (torsionMap x σ T) = T := by
  apply Subtype.ext
  change act x σ⁻¹ (act x σ T.val) = T.val
  rw [← act_mul,inv_mul_cancel,act_one]

def torsionAction (x : Label) (σ : G) : torsion x ≃+ torsion x where
  toFun := torsionMap x σ
  invFun := torsionMap x σ⁻¹
  left_inv := torsion_inv x σ
  right_inv := fun T => by simpa only [inv_inv] using torsion_inv x σ⁻¹ T
  map_add' := map_add _

def cocycleValue (z : everywhere x) (σ : G) : torsion x :=
  ⟨z.val σ,(isCocycle z).2.1 σ⟩

theorem cocycle_lc (z : everywhere x) : IsLocallyConstant (cocycleValue z) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (isCocycle z).1 σ] with τ he
  exact Subtype.ext he

theorem cocycle_mul (z : everywhere x) (σ τ : G) :
    cocycleValue z (σ*τ) = cocycleValue z σ + torsionAction x σ (cocycleValue z τ) :=
  Subtype.ext ((isCocycle z).2.2 σ τ)

def base (x : Label) : Orbit.Mat K :=
  Orbit.B0 (x.1 : K) x.2.1 x.2.2.1 x.2.2.2

theorem base_fixed (x : Label) (σ : G) : Orbit.χ ℚ σ (base x) = base x := by
  ext i j
  rw [Orbit.χ_apply]
  fin_cases i <;> fin_cases j <;> simp [base,Orbit.B0]

structure Stabilizer (x : Label) where
  i : torsion x → Orbit.G K
  add : ∀ a b, i (a+b) = i a * i b
  inj : Function.Injective i
  equivariant : ∀ σ a, Orbit.γ ℚ σ (i a) = i (torsionAction x σ a)
  image : ∀ u : Orbit.G K, u • base x = base x ↔ ∃ a, i a = u

namespace Stabilizer
variable (S : Stabilizer x)

def datum : OrbitDescent.Datum G (Orbit.G K) (Orbit.Mat K) (torsion x) where
  γ := Orbit.γ ℚ
  χ := Orbit.χ ℚ
  α := torsionAction x
  compatible := Orbit.χ_smul ℚ
  lc := Orbit.γ_locallyConstant ℚ
  base := base x
  fixed := base_fixed x
  i := S.i
  i_add := S.add
  faithful := S.inj
  equivariant := S.equivariant
  stabilizer := S.image

theorem cohomologous_iff (z w : everywhere x) :
    S.datum.Cohomologous (cocycleValue z) (cocycleValue w) ↔
    (QuotientAddGroup.mk z : Sel₂ x) = QuotientAddGroup.mk w := by
  rw [same_class_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val,a.property,fun σ => ?_⟩
    rw [sub_eq_sub_iff_add_eq_add,add_comm (act x σ a.val)]
    exact congrArg Subtype.val (ha σ)
  · rintro ⟨T,hT,he⟩
    refine ⟨⟨T,hT⟩,fun σ => ?_⟩
    apply Subtype.ext
    change w.val σ + T = z.val σ + act x σ T
    rw [add_comm (z.val σ),← sub_eq_sub_iff_add_eq_add]
    exact he σ

theorem sameOrbit_iff {z w : everywhere x} {u v : Orbit.G K}
    (hu : S.datum.Represents (cocycleValue z) u) (hv : S.datum.Represents (cocycleValue w) v) :
    (∃ m : Orbit.G ℚ, Orbit.G.map (algebraMap ℚ K) m • (u • base x) = v • base x) ↔
      (QuotientAddGroup.mk z : Sel₂ x) = QuotientAddGroup.mk w := by
  rw [← S.cohomologous_iff,← S.datum.sameOrbit_iff hu hv]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨_,(Orbit.γ_fixed_iff ℚ _).mpr ⟨m,rfl⟩,hm⟩
  · rintro ⟨m,hm,he⟩
    obtain ⟨g,rfl⟩ := (Orbit.γ_fixed_iff ℚ m).mp hm
    exact ⟨g,he⟩

theorem trivial {z : everywhere x} {u : Orbit.G K}
    (hu : S.datum.Represents (cocycleValue z) u)
    (ht : ∀ v : Rational x, v+v=0 → v=0)
    {g : Orbit.G ℚ} (he : Orbit.G.map (algebraMap ℚ K) g • (u • base x) = u • base x) :
    g = 1 := by
  apply Orbit.G.map_injective _ (algebraMap ℚ K).injective
  rw [map_one]
  apply S.datum.trivial_stabilizer hu _ ((Orbit.γ_fixed_iff ℚ _).mpr ⟨g,rfl⟩) he
  intro a ha
  obtain ⟨P,hP⟩ := fixed_geo ℚ (x := x) a.val fun σ => congrArg Subtype.val (ha σ)
  have hp : P + P = 0 := by
    apply geo_injective ℚ x
    rw [map_add,hP,map_zero]
    exact a.property
  apply Subtype.ext
  rw [← hP,ht P hp]
  rfl

end Stabilizer
end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.Stabilizer.sameOrbit_iff
#print axioms TwoMarked.Selmer.Descent.Stabilizer.trivial
