import DescentLocal

/-!
# Geometric local representatives

A local coboundary witness lies over a rational local point. Translating
the witness by a rational point changes this point by a double and leaves
the cocycle unchanged.
-/

open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace TwoMarked.Selmer.Descent

variable (F : Type) [Field F] [CharZero F] [DecidableEq F] {x : Label}

def geo (x : Label) : Points x F →+ Points x (AlgebraicClosure F) :=
  Point.map (W' := (model x).toAffine) (Algebra.ofId F (AlgebraicClosure F))

omit [CharZero F] in
theorem geo_injective (x : Label) : Function.Injective (geo F x) :=
  Point.map_injective _

theorem geo_fixed (P : Points x F) (τ : LocalGroup F) :
    localAct F x τ (geo F x P) = geo F x P := by
  rcases P with _|⟨a,b,h⟩
  · rfl
  simp only [geo,localAct,Point.map_some,Point.some.injEq]
  exact ⟨τ.commutes a,τ.commutes b⟩

theorem fixed_geo (Q : Points x (AlgebraicClosure F))
    (h : ∀ τ : LocalGroup F, localAct F x τ Q = Q) : ∃ P : Points x F, geo F x P = Q := by
  rcases Q with _|⟨a,b,hab⟩
  · exact ⟨0,rfl⟩
  have hf (τ : LocalGroup F) : τ a = a ∧ τ b = b := by
    have he := h τ
    simp only [localAct,Point.map_some,Point.some.injEq] at he
    exact he
  obtain ⟨u,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a).mpr
    fun τ => (hf τ).1
  obtain ⟨v,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) b).mpr
    fun τ => (hf τ).2
  have hh := ((model x).toAffine.baseChange_nonsingular
    (Algebra.ofId F (AlgebraicClosure F)).injective u v).mp hab
  exact ⟨.some u v hh,rfl⟩

def LocalLift (z : everywhere x) (Q : Points x (AlgebraicClosure F)) : Prop :=
  ∀ τ : LocalGroup F, push F x (z.val (restrict F τ)) = localAct F x τ Q - Q

theorem local_half (z : everywhere x) (hv : LocallyTrivial x F) :
    ∃ P : Points x F, ∃ Q : Points x (AlgebraicClosure F),
      Q + Q = geo F x P ∧ LocalLift F z Q := by
  obtain ⟨Q,hQ⟩ := hv z
  have hf (τ : LocalGroup F) : localAct F x τ (Q + Q) = Q + Q := by
    rw [← sub_eq_zero,map_add,← sub_add_sub_comm,← hQ,← map_add,
      (isCocycle z).2.1,map_zero]
  obtain ⟨P,hP⟩ := fixed_geo F _ hf
  exact ⟨P,Q,hP.symm,hQ⟩

theorem shift_local {P : Points x F} {Q : Points x (AlgebraicClosure F)}
    {z : everywhere x} (hQ : Q+Q = geo F x P) (hz : LocalLift F z Q) (R : Points x F) :
    (Q + geo F x R) + (Q + geo F x R) = geo F x (P + (R+R)) ∧
      LocalLift F z (Q + geo F x R) := by
  constructor
  · rw [add_add_add_comm,hQ,map_add,map_add]
  · intro τ
    rw [hz τ,map_add,geo_fixed,add_sub_add_right_eq_sub]

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.local_half
#print axioms TwoMarked.Selmer.Descent.shift_local
