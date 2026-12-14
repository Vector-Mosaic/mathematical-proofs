import XBase

/-!
# Four-step paths at 103

A vertex retains the generator up to sign. In particular we do not
identify all generators of the same level subgroup at this stage.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors


scoped instance : Fact (Nat.Prime 103) := ⟨by decide⟩

abbrev R := ZMod 103
abbrev Vertex := R × R

def edge (u v : Vertex) : Prop :=
  ∃ e : R, poly u.1 u.2 e = 0 ∧ stepPair u e = v

def Wheel (A B C D : Vertex) : Prop :=
  (A = (11,20) ∧ B = (71,25) ∧ C = (92,13) ∧ D = (65,57)) ∨
  (A = (13,60) ∧ B = (46,71) ∧ C = (62,63) ∧ D = (33,102)) ∨
  (A = (18,47) ∧ B = (98,56) ∧ C = (84,91) ∧ D = (41,3)) ∨
  (A = (21,68) ∧ B = (77,95) ∧ C = (63,33) ∧ D = (100,23)) ∨
  (A = (22,87) ∧ B = (83,84) ∧ C = (48,8) ∧ D = (42,99))

def Listed (A B C D : Vertex) : Prop :=
  Wheel A B C D ∨ Wheel B C D A ∨ Wheel C D A B ∨ Wheel D A B C

def dot (u : Vertex) : (base R).toAffine.Point := 5 • paint u.1 u.2

end PrimeTwists.Marked11
