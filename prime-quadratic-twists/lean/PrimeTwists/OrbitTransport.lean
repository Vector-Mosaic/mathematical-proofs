module

public import PrimeTwists.ReductionModel

@[expose] public section

/-!
# Local transport for both orientations

Negating a shell orbit need not negate its chosen representative literally.
The two changes of representative act by units on the source and target.
Their determinants are one, so the same multiplier serves both tangents.
-/

noncomputable section
namespace PrimeTwists.ReductionModel
open scoped OrderTate
open Orientations OrientationCube CMWindow LatticeTheta

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {n : ℕ} {δ : ℤ}

/-- A reduced intertwiner between orbit representatives at a prime of the
fixed discriminant. Its determinant is the prescribed multiplier. -/
structure MatrixWitness (M : ReductionModel n δ s) {m : ℕ} (o o' : M.Orbits m)
    (j : ↥δ.natAbs.primeFactors) (h : ℤ) where
  f : Matrix (Fin 2) (Fin 2) (ZMod j.val)
  hint : (M.tate o'.1 j).red ((M.A o'.1).ι o'.2.out.val) * f =
    f * (M.tate o.1 j).red ((M.A o.1).ι o.2.out.val)
  hdet : f.det = (h : ZMod j.val)
  hne : f.det ≠ 0

namespace MatrixWitness

theorem across_negation {R : Type} [Ring R] {X Y X' Y' L U f : R}
    (h : Y * f = f * X) (hl : Y' * L = L * -Y) (hu : U * X' = -X * U) :
    Y' * (L * f * U) = (L * f * U) * X' := by
  calc
    _ = (Y' * L) * (f * U) := by simp only [mul_assoc]
    _ = L * ((-Y * f) * U) := by rw [hl]; simp only [mul_assoc]
    _ = L * ((f * -X) * U) := by rw [neg_mul, h, mul_neg]
    _ = _ := by simp only [mul_assoc, hu]

theorem det_one {A : OrderLattice} {r : ℕ} [Fact r.Prime] (T : OrderTate A r)
    (g : A.Rˣ) : (T.red g).det = 1 := by
  rw [OrderTate.red_det, T.deg_unit, Int.cast_one]

variable {M : ReductionModel n δ s} {j : ↥δ.natAbs.primeFactors} {h : ℤ}

/-- Transport the witness to the negated orbits, correcting the two choices
of representatives by the target unit and the inverse source unit. -/
def opposite {m : ℕ} {o o' : M.Orbits m} (F : M.MatrixWitness o o' j h) :
    M.MatrixWitness (M.opposite o) (M.opposite o') j h := by
  let g := ((M.A o.1).neg_out_ι o.2).choose
  let g' := ((M.A o'.1).neg_out_ι o'.2).choose
  let L := (M.tate o'.1 j).red g'
  let U := (M.tate o.1 j).red (↑g⁻¹)
  have he : (L * F.f * U).det = F.f.det := by
    rw [Matrix.det_mul, Matrix.det_mul, show L.det = 1 from det_one _ g',
      show U.det = 1 from det_one _ g⁻¹, one_mul, mul_one]
  refine ⟨L * F.f * U, ?_, he.trans F.hdet, he.symm ▸ F.hne⟩
  apply across_negation F.hint
  · change (M.tate o'.1 j).red ((M.A o'.1).ι (-o'.2).out.val) * (M.tate o'.1 j).red g' =
      (M.tate o'.1 j).red g' * -(M.tate o'.1 j).red ((M.A o'.1).ι o'.2.out.val)
    rw [← map_mul, ((M.A o'.1).neg_out_ι o'.2).choose_spec, mul_assoc, Units.inv_mul,
      mul_one, map_mul, map_neg]
  · change (M.tate o.1 j).red (↑g⁻¹) * (M.tate o.1 j).red ((M.A o.1).ι (-o.2).out.val) =
      -(M.tate o.1 j).red ((M.A o.1).ι o.2.out.val) * (M.tate o.1 j).red (↑g⁻¹)
    rw [← map_mul, ((M.A o.1).neg_out_ι o.2).choose_spec, ← mul_assoc, ← mul_assoc,
      Units.inv_mul, one_mul, map_mul, map_neg]

/-- Pass from an orbit matrix to the torsion transport of the actual shell. -/
def transport {ε : ℤˣ} {H : Type} [CommGroup H] {D : Prescription GQ H}
    {W : CMWindow n δ ε p D} {b : TangentBasis p s.field} {m : Shell D}
    {o o' : M.Orbits m.val} (F : M.MatrixWitness o o' j h) :
    Transport (r := j.val) ((M.shell W b m).T o.1 o.2.out j)
      ((M.shell W b m).T o'.1 o'.2.out j) h :=
  OrderTate.transport D (Int.squarefree_natAbs.mpr (W.pair m).fixed) W.fixed
    (M.tate o.1) (M.tate o'.1) o.2.out.val (shell_useful (b:=δ.natAbs) (M.A o.1).hN m o.2.out)
    o'.2.out.val (shell_useful (b:=δ.natAbs) (M.A o'.1).hN m o'.2.out) j h
    F.f F.hint F.hdet F.hne

end MatrixWitness

#print axioms MatrixWitness.opposite
#print axioms MatrixWitness.transport
end PrimeTwists.ReductionModel
