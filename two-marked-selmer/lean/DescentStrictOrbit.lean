import DescentTransport
import DescentFamily
import OrbitStrict
import LocalLiftRoot

/-!
# The first projective root and the split prime

For a rational tensor representing a Selmer class, a first-slot root
at the distinguished finite place is precisely the strict condition.
Among such tensors irreducibility is equivalent to a nonzero class.
-/
noncomputable section
open scoped Classical
namespace TwoMarked.Selmer.Descent
variable {x : Label} {p : ℕ} [Fact p.Prime]

theorem strict_real (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    TwoMarked.strict order x = (Nat.card (StrictNonzero hp hx) : ℝ) := by
  rw [TwoMarked.strict,order_count hp hx]
  push_cast
  ring

theorem split_sep (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    x.2.2.1 + 2*x.2.2.2 ≠ 0 := by exact_mod_cast (Orbit.split_regular hp hx).2

theorem first_root {F : Type} [Field F] (B : Orbit.Mat F) :
    Orbit.HasRoot B 0 ↔ TwoMarked.LocalLift.HasRoot B := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨v 0,v 1,?_,he⟩
    by_contra! hh
    exact hv (funext fun i => by fin_cases i; exact hh.1; exact hh.2)
  · rintro ⟨a,b,hab,he⟩
    refine ⟨![a,b],?_,he⟩
    intro hh
    exact hab.elim (fun h => h (congrFun hh 0)) (fun h => h (congrFun hh 1))

theorem label_coeff (F : Type) [Field F] [CharZero F] {B : Orbit.Mat ℚ}
    (hb : Orbit.label B = data ℚ x) : Orbit.label (coeff F B) = data F x := by
  rw [coeff,Orbit.map_label,hb]
  simp only [data,map_intCast]

variable {B : Orbit.Mat ℚ} {z : everywhere x}

theorem local_root_iff (F : Type) [Field F] [CharZero F]
    (hd : (model x).Δ ≠ 0) (hr : x.2.2.1 + 2*x.2.2.2 ≠ 0)
    (hv : LocallyTrivial x F) (h : (stabilizer x hd hr).Attached z B) :
    localize F hd hv (QuotientAddGroup.mk z) = 0 ↔
      TwoMarked.LocalLift.HasRoot (coeff F B) := by
  have hl := label_coeff F ((stabilizer x hd hr).label_of_attached h)
  rw [local_zero_iff F hd hr hv h,← first_root]
  exact Orbit.zero_iff_root hl (delta F hd) (separate F hr)

abbrev splitStabilizer (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :=
  stabilizer x (split_smooth hp hx) (split_sep hp hx)

theorem strict_iff_root (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (h : (splitStabilizer hp hx).Attached z B) :
    (QuotientAddGroup.mk z : Sel₂ x) ∈ strictAt hp hx ↔
      TwoMarked.LocalLift.HasRoot (coeff ℚ_[p] B) :=
  local_root_iff ℚ_[p] (split_smooth hp hx) (split_sep hp hx) (padic x p) h

theorem strict_nonzero_iff (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (h : (splitStabilizer hp hx).Attached z B)
    (hs : (QuotientAddGroup.mk z : Sel₂ x) ∈ strictAt hp hx) :
    (QuotientAddGroup.mk z : Sel₂ x) ≠ 0 ↔ Orbit.Irreducible B := by
  have hl := (splitStabilizer hp hx).label_of_attached h
  rw [Ne,(splitStabilizer hp hx).zero_iff h]
  constructor
  · exact Orbit.strict_irreducible hp hx hl ((local_zero_iff ℚ_[p] (split_smooth hp hx)
      (split_sep hp hx) (padic x p) h).mp hs)
  · intro hi he
    obtain ⟨hd,hr⟩ := Orbit.split_regular hp hx
    exact hi 0 ((Orbit.zero_iff_root hl hd hr).mp he)

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.strict_iff_root
#print axioms TwoMarked.Selmer.Descent.strict_nonzero_iff
