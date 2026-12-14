import ECLineAction

/-!
# Faithfulness of the CM action

The endomorphism ring has characteristic zero, even when the base
field has positive characteristic. Hence a kernel in the ring of
integers contracts to zero over the integers and is itself zero.
-/

namespace PrimeTwists.Elliptic
open scoped NumberField

theorem cm_injective {K : Type} [Field K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {F : Canonical.Domain}
    (a : 𝓞 F.K →+* Endo W) : Function.Injective a := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  refine Ideal.eq_bot_of_under_eq_bot (R := ℤ) ?_
  ext m
  simp [Ideal.under_def, RingHom.mem_ker]

#print axioms cm_injective
end PrimeTwists.Elliptic
