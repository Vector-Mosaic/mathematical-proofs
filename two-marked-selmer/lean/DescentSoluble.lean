import DescentStrictOrbit
import MaskBase

/-!
# Descent from a locally soluble tensor

Use exactly the same algebraic closures and restriction maps at every
place as in the definition of the Selmer group.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} {B : Orbit.Mat ℚ}

/-- The needed geometric statement over an individual field. -/
def CoverCriterion (x : Label) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] {B : Orbit.Mat F}
    {g : Orbit.G (AlgebraicClosure F)},
    g • unitTensor (AlgebraicClosure F) x = (algebraMap F (AlgebraicClosure F)).mapMatrix B →
    ∀ (t : LocalGroup F → Points x (AlgebraicClosure F)) (ht : ∀ τ, t τ + t τ = 0),
    (∀ τ, Orbit.γ F τ g = g * translate (t τ) (ht τ)) →
    (TwoMarked.LocalLift.Soluble B ↔ ∃ Q, ∀ τ, t τ = localAct F x τ Q - Q)

theorem is_cocycle (S : Stabilizer x) {u : Orbit.G K} {f : G → torsion x}
    (hf : S.datum.Represents f u) :
    (fun σ => (f σ).val) ∈ cocycles x :=
  ⟨(S.datum.locally_constant_of_represents hf).comp Subtype.val,
    fun σ => (f σ).property,
    fun σ τ => congrArg Subtype.val (S.datum.crossed_of_represents hf σ τ)⟩

variable (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (hc : CoverCriterion x)

include hc in
theorem soluble_iff (F : Type) [Field F] [CharZero F]
    {u : Orbit.G K} {f : G → torsion x} (hu : u • base x = liftMatrix B)
    (hf : (stabilizer x hd hr).datum.Represents f u) :
    TwoMarked.LocalLift.Soluble (coeff F B) ↔ (fun σ => (f σ).val) ∈ trivialAt F x := by
  let t := fun τ => push F x (f (restrict F τ)).val
  have ht (τ) : t τ + t τ = 0 := by
    unfold t
    rw [← map_add,show (f (restrict F τ)).val + (f (restrict F τ)).val = 0
      from (f (restrict F τ)).property,map_zero]
  refine hc F (locGroup_matrix F hu) t ht ?_
  intro τ
  rw [locGroup_act]
  have he : Orbit.γ ℚ (restrict F τ) u = u * (stabilizer x hd hr).i (f (restrict F τ)) :=
    hf _
  rw [he,map_mul]
  exact congrArg (locGroup F u * ·) (stabilizer_push F hd hr _)

include hc hd hr in
theorem from_soluble (hb : Orbit.label B = data ℚ x)
    (hreal : TwoMarked.LocalLift.Soluble (Mask.real B))
    (hpad : ∀ p : Nat.Primes, TwoMarked.LocalLift.Soluble (Glue.atPlace B p)) :
    ∃ z, (stabilizer x hd hr).Attached z B := by
  obtain ⟨u,hu⟩ := (Orbit.smooth_fiber (delta K hd) (separate K hr)).mp (label_coeff K hb)
  change u • base x = liftMatrix B at hu
  let S := stabilizer x hd hr
  have hfix (σ : G) : S.datum.χ σ (u • S.datum.base) = u • S.datum.base := by
    change Orbit.χ ℚ σ (u • base x) = u • base x
    rw [hu]
    exact (Orbit.χ_fixed_iff ℚ _).mpr ⟨B,rfl⟩ σ
  obtain ⟨f,hf⟩ := S.datum.exists_representative u hfix
  have hm : (fun σ => (f σ).val) ∈ everywhere x := by
    refine AddSubgroup.mem_inf.mpr ⟨AddSubgroup.mem_inf.mpr ⟨is_cocycle S hf,
      (soluble_iff hd hr hc ℝ hu hf).mp hreal⟩,AddSubgroup.mem_iInf.mpr fun p => ?_⟩
    exact (soluble_iff hd hr hc (Glue.Local p) hu hf).mp (hpad p)
  exact ⟨⟨_,hm⟩,u,hf,hu⟩

include hc in
theorem to_soluble {z : everywhere x} (h : (stabilizer x hd hr).Attached z B) :
    TwoMarked.LocalLift.Soluble (Mask.real B) ∧
      ∀ p : Nat.Primes, TwoMarked.LocalLift.Soluble (Glue.atPlace B p) := by
  obtain ⟨u,hf,hu⟩ := h
  obtain ⟨ha,hp⟩ := AddSubgroup.mem_inf.mp z.property
  refine ⟨(soluble_iff hd hr hc ℝ hu hf).mpr (AddSubgroup.mem_inf.mp ha).2,fun p => ?_⟩
  exact (soluble_iff hd hr hc (Glue.Local p) hu hf).mpr (AddSubgroup.mem_iInf.mp hp p)

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.from_soluble
#print axioms TwoMarked.Selmer.Descent.to_soluble
