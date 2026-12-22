import DescentGeometric

/-!
# The local Kummer condition on explicit cocycles

The global representative is arbitrary in Z¹(ℚ,E[2]). No Selmer condition
at this place or any other place is assumed. The local class of the
restriction equals the connecting class of P when their difference
is the coboundary of a *single* geometric two-torsion point.
-/

noncomputable section
open scoped Classical
namespace TwoMarked.Selmer
open Descent

variable (F : Type) [Field F] [CharZero F] {x : Label}

/-- The local class of the restricted cocycle is represented by the
Kummer cocycle of P. Q is a geometric half of P. T witnesses equality
of classes in the two-torsion coefficient module. -/
def RepresentsKummer (c : Cochain x) (P : Points x F) : Prop :=
  ∃ Q : Points x (AlgebraicClosure F), Q + Q = geo F x P ∧
    ∃ T : Points x (AlgebraicClosure F), T + T = 0 ∧
      ∀ τ : LocalGroup F,
        push F x (c (restrict F τ)) - (localAct F x τ Q - Q) = localAct F x τ T - T

theorem representsKummer_iff {c : Cochain x} {P : Points x F} :
    RepresentsKummer F c P ↔ ∃ Q : Points x (AlgebraicClosure F), Q + Q = geo F x P ∧
      ∀ τ : LocalGroup F, push F x (c (restrict F τ)) = localAct F x τ Q - Q := by
  constructor
  · rintro ⟨Q,hQ,T,hT,h⟩
    refine ⟨Q+T,by rw [add_add_add_comm,hQ,hT,add_zero],fun τ => ?_⟩
    rw [map_add,← sub_add_sub_comm,add_comm,← sub_eq_iff_eq_add,h]
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q,hQ,0,add_zero _,fun τ => by rw [h,sub_self,map_zero,sub_zero]⟩

/-- An arbitrary choice of half gives the same class. No global
assumption on c is needed for this comparison. -/
theorem representsKummer_half_iff {c : Cochain x} {P : Points x F}
    {Q : Points x (AlgebraicClosure F)} (hQ : Q + Q = geo F x P) :
    RepresentsKummer F c P ↔ ∃ T : Points x (AlgebraicClosure F), T + T = 0 ∧
      ∀ τ : LocalGroup F,
        push F x (c (restrict F τ)) - (localAct F x τ Q - Q) = localAct F x τ T - T := by
  refine ⟨fun h => ?_, fun h => ⟨Q,hQ,h⟩⟩
  obtain ⟨R,hR,hr⟩ := (representsKummer_iff F).mp h
  refine ⟨R-Q,by rw [sub_add_sub_comm,hR,hQ,sub_self],fun τ => ?_⟩
  rw [hr,map_sub]
  abel

theorem trivialAt_iff_exists_kummer {c : Cochain x} (hc : c ∈ cocycles x) :
    c ∈ trivialAt F x ↔ ∃ P : Points x F, RepresentsKummer F c P := by
  constructor
  · rintro ⟨Q,hQ⟩
    have hf (τ : LocalGroup F) : localAct F x τ (Q+Q) = Q+Q := by
      rw [← sub_eq_zero,map_add,← sub_add_sub_comm,← hQ,← map_add,hc.2.1,map_zero]
    obtain ⟨P,hP⟩ := fixed_geo F _ hf
    exact ⟨P,(representsKummer_iff F).mpr ⟨Q,hP.symm,hQ⟩⟩
  · rintro ⟨P,hP⟩
    obtain ⟨Q,_,hQ⟩ := (representsKummer_iff F).mp hP
    exact ⟨Q,hQ⟩

end TwoMarked.Selmer
#print axioms TwoMarked.Selmer.representsKummer_half_iff
#print axioms TwoMarked.Selmer.trivialAt_iff_exists_kummer
