import DescentAction
import Obstruction

/-! The local-global obstruction and a rational representative for each
Selmer class. No comparison of point counts is used to establish existence. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent

def liftMatrix (B : Orbit.Mat ℚ) : Orbit.Mat K := (algebraMap ℚ K).mapMatrix B

theorem liftMatrix_injective : Function.Injective liftMatrix := by
  intro B C he
  exact Matrix.ext fun i j => (algebraMap ℚ K).injective
    (congrArg (fun m => m i j) he)

theorem liftMatrix_action (m : Orbit.G ℚ) (B : Orbit.Mat ℚ) :
    liftMatrix (m • B) = Orbit.G.map (algebraMap ℚ K) m • liftMatrix B :=
  Orbit.G.map_smul _ _ _

def data (F : Type) [Field F] (x : Label) : Orbit.Data F :=
  ((x.1 : F),x.2.1,x.2.2.1,x.2.2.2)

namespace Stabilizer
variable {x : Label} (S : Stabilizer x)

def localCondition : Prop :=
  ∀ z : everywhere x,
    Obstruction.LocalTrivial (fun σ => S.i (cocycleValue z σ)) ℝ ∧
    ∀ (p : ℕ) [Fact p.Prime], Obstruction.LocalTrivial (fun σ => S.i (cocycleValue z σ)) (Padic p)

theorem represents (hl : S.localCondition) (z : everywhere x) :
    ∃ u : Orbit.G K, S.datum.Represents (cocycleValue z) u := by
  have hmul (σ τ : G) :
      S.i (cocycleValue z (σ*τ)) = S.i (cocycleValue z σ) * Orbit.γ ℚ σ (S.i (cocycleValue z τ)) := by
    rw [cocycle_mul,S.add,S.equivariant]
  obtain ⟨u,hu⟩ := Obstruction.trivial _ ((cocycle_lc z).comp S.i) hmul (hl z).1 (hl z).2
  exact ⟨u,fun σ => (eq_inv_mul_iff_mul_eq.mp (hu σ)).symm⟩

def Attached (z : everywhere x) (B : Orbit.Mat ℚ) : Prop :=
  ∃ u : Orbit.G K, S.datum.Represents (cocycleValue z) u ∧ u • base x = liftMatrix B

theorem has_matrix (hl : S.localCondition) (z : everywhere x) :
    ∃ B : Orbit.Mat ℚ, S.Attached z B := by
  obtain ⟨u,hu⟩ := S.represents hl z
  obtain ⟨B,hB⟩ := (Orbit.χ_fixed_iff ℚ (u • base x)).mp (S.datum.fixed_of_represents hu)
  exact ⟨B,u,hu,hB.symm⟩

theorem label_of_attached {z : everywhere x} {B : Orbit.Mat ℚ} (h : S.Attached z B) :
    Orbit.label B = data ℚ x := by
  obtain ⟨u,_,hu⟩ := h
  obtain ⟨g,rfl⟩ := Orbit.project_surjective u
  have he : Orbit.label (liftMatrix B) = data K x := by
    rw [← hu]
    exact (Orbit.label_invariant g.property _).trans (Orbit.label_B0 ..)
  rw [liftMatrix,Orbit.map_label,data] at he
  simp only [Prod.mk.injEq] at he
  apply Prod.ext
  · exact (algebraMap ℚ K).injective (he.1.trans (map_intCast _ _).symm)
  apply Prod.ext
  · exact (algebraMap ℚ K).injective (he.2.1.trans (map_intCast _ _).symm)
  exact Prod.ext ((algebraMap ℚ K).injective (he.2.2.1.trans (map_intCast _ _).symm))
    ((algebraMap ℚ K).injective (he.2.2.2.trans (map_intCast _ _).symm))

abbrev RationalOrbits := Quotient (MulAction.orbitRel (Orbit.G ℚ) (Orbit.Mat ℚ))

def orbitOf (B : Orbit.Mat ℚ) : RationalOrbits := Quotient.mk _ B

theorem attached_iff {z w : everywhere x} {B C : Orbit.Mat ℚ}
    (hz : S.Attached z B) (hw : S.Attached w C) :
    orbitOf B = orbitOf C ↔ (QuotientAddGroup.mk z : Sel₂ x) = QuotientAddGroup.mk w := by
  obtain ⟨u,hu,he⟩ := hz
  obtain ⟨v,hv,hf⟩ := hw
  rw [orbitOf,orbitOf,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff,
    eq_comm (a := (QuotientAddGroup.mk z : Sel₂ x)),← S.sameOrbit_iff hv hu,he,hf]
  simp only [← liftMatrix_action,liftMatrix_injective.eq_iff]

def realization (hl : S.localCondition) (c : Sel₂ x) : Orbit.Mat ℚ :=
  (S.has_matrix hl c.out).choose

theorem realization_attached (hl : S.localCondition) (c : Sel₂ x) :
    S.Attached c.out (S.realization hl c) := (S.has_matrix hl c.out).choose_spec

theorem realization_label (hl : S.localCondition) (c : Sel₂ x) :
    Orbit.label (S.realization hl c) = data ℚ x :=
  S.label_of_attached (S.realization_attached hl c)

def orbitEmbedding (hl : S.localCondition) : Sel₂ x ↪ RationalOrbits where
  toFun c := orbitOf (S.realization hl c)
  inj' := by
    intro c d he
    have h := (S.attached_iff (S.realization_attached hl c) (S.realization_attached hl d)).mp he
    exact c.out_eq.symm.trans (h.trans d.out_eq)

theorem orbitEmbedding_eq (hl : S.localCondition) {z : everywhere x} {B : Orbit.Mat ℚ}
    (h : S.Attached z B) : S.orbitEmbedding hl (QuotientAddGroup.mk z) = orbitOf B :=
  (S.attached_iff (S.realization_attached hl _) h).2
    (Quotient.out_eq (QuotientAddGroup.mk z : Sel₂ x))

theorem trivial_at_matrix {z : everywhere x} {B : Orbit.Mat ℚ} (h : S.Attached z B)
    (ht : ∀ v : Rational x, v+v=0 → v=0)
    {g : Orbit.G ℚ} (he : g • B = B) : g = 1 := by
  obtain ⟨u,hu,hu'⟩ := h
  apply S.trivial hu ht
  rw [hu',← liftMatrix_action,he]

end Stabilizer
end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.Stabilizer.orbitEmbedding
#print axioms TwoMarked.Selmer.Descent.Stabilizer.realization_label
#print axioms TwoMarked.Selmer.Descent.Stabilizer.trivial_at_matrix
