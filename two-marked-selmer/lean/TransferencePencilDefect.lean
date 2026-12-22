import TransferencePencilCount

/-! # Integer tests for the shifted row Gram matrix

Here s = aλ. Writing the shift this way allows all equations to have
integral coefficients without choosing any square roots. -/

namespace TwoMarked.Incidence.Pencil

def Defect (u v w z : Block) : Prop :=
  let a := inner u u
  let b := inner u v
  let c := inner u w
  let s := b*c-a*inner v w
  let d := a*inner u z-s
  a ≠ 0 ∧ s ≠ 0 ∧ a*inner v v = b^2 ∧ a*inner w w = c^2 ∧
  a^2*inner v z = b*d ∧ a^2*inner w z = c*d ∧ a^3*inner z z = d^2

end TwoMarked.Incidence.Pencil
