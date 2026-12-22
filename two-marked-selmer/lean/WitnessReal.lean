import LocalLiftRealMass

/-! Restate the real counts in the quotient and torsion notation of WitnessMass. -/

noncomputable section
open WeierstrassCurve
open scoped Classical
namespace TwoMarked.Witness

theorem real_formula (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    let G := W.toAffine.Point
    let D := (nsmulAddMonoidHom (α := G) 2).range
    Finite (G ⧸ D) ∧ Finite (Submodule.torsionBy ℤ G 2) ∧
      2*Nat.card (G ⧸ D) = Nat.card (Submodule.torsionBy ℤ G 2) := by
  let e : ↥(Submodule.torsionBy ℤ W.toAffine.Point 2) ≃ LocalLift.RealPlace.Torsion W :=
    Equiv.subtypeEquivRight fun P => by simp [Submodule.mem_torsionBy_iff,two_smul]
  obtain ⟨hq,ht,_⟩ := LocalLift.RealPlace.real_mass W
  refine ⟨hq,Finite.of_equiv _ e.symm,?_⟩
  rw [Nat.card_congr e]
  rcases LocalLift.RealPlace.real_counts W with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rw [b] <;> change 2*Nat.card (LocalLift.RealPlace.Mod2 W) = _ <;> rw [a]

#print axioms real_formula
end TwoMarked.Witness
