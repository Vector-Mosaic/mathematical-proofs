import CovolumePrincipal
import JacobianChart

/-! # One integral unimodular chart over a p-adic residue ball -/
noncomputable section
open Matrix Set Metric MeasureTheory TwoMarked.Orbit TwoMarked.Jacobian.PadicVolume
open scoped MatrixGroups ENNReal
namespace TwoMarked.Covolume

variable (p : ℕ) [Fact p.Prime]
abbrev PTriple := Fin 3 → ℚ_[p]
abbrev LocalParam := Fin 4 → PTriple p

def localDisc : Set ℚ_[p] := closedBall 0 (radius p (level p))
def tripleSource : Set (PTriple p) := univ.pi (fun _ => localDisc p)
def localSource : Set (LocalParam p) := univ.pi (fun _ => tripleSource p)

variable {p}

theorem disc_mod (x : ℤ_[p]) : (x : ℚ_[p]) ∈ localDisc p ↔ red p x = 0 := by
  rw [localDisc, mem_closedBall, ← PadicInt.coe_zero, congruent, map_zero]
  rfl

def toInteger (z : ↥(tripleSource p)) (i : Fin 3) : ℤ_[p] :=
  ⟨z.val i, by
    have h : z.val i ∈ localDisc p := z.property i (mem_univ _)
    rw [localDisc, mem_closedBall,dist_zero_right] at h
    exact h.trans (radius_le _)⟩

theorem toInteger_mod (z : ↥(tripleSource p)) (i : Fin 3) : red p (toInteger z i) = 0 :=
  (disc_mod _).mp (z.property i (mem_univ _))

theorem red_unit {a : ℤ_[p]} (ha : red p a = 1) : IsUnit a := by
  have : Fact (1 < p ^ level p) := ⟨lt_trans (by decide) (level_gt_two _)⟩
  let := IsLocalHom.of_surjective (red p) (to_residue_surjective p (level p))
  exact isUnit_of_map_unit (red p) _ (ha.symm ▸ isUnit_one)

def firstUnit (z : ↥(tripleSource p)) : ℤ_[p]ˣ :=
  (red_unit (a := 1 + toInteger z 0) (by rw [map_add,map_one,toInteger_mod,add_zero])).unit

theorem firstUnit_mod (z : ↥(tripleSource p)) : red p (firstUnit z : ℤ_[p]) = 1 := by
  change red p (1 + toInteger z 0) = 1
  rw [map_add,map_one,toInteger_mod,add_zero]

theorem firstUnit_inv_mod (z : ↥(tripleSource p)) :
    red p (↑(firstUnit z)⁻¹ : ℤ_[p]) = 1 := by
  calc
    _ = red p (↑(firstUnit z)⁻¹ : ℤ_[p]) * red p (firstUnit z : ℤ_[p]) := by
      rw [firstUnit_mod,mul_one]
    _ = 1 := by rw [← map_mul, Units.inv_mul,map_one]

theorem coe_unit_inv (u : ℤ_[p]ˣ) :
    ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) = ((↑u : ℤ_[p]) : ℚ_[p])⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  rw [← PadicInt.coe_mul,Units.mul_inv,PadicInt.coe_one]

theorem firstUnit_coe (z : ↥(tripleSource p)) :
    ((firstUnit z : ℤ_[p]) : ℚ_[p]) = 1 + z.val 0 := by
  change ((1 + toInteger z 0 : ℤ_[p]) : ℚ_[p]) = _
  rw [PadicInt.coe_add,PadicInt.coe_one]
  rfl

theorem first_nonzero (z : ↥(tripleSource p)) : 1 + z.val 0 ≠ 0 := by
  rw [← firstUnit_coe]
  exact ((firstUnit z).isUnit.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero

def slInteger (z : ↥(tripleSource p)) : SL(2,ℤ_[p]) :=
  ⟨!![(firstUnit z:ℤ_[p]), (firstUnit z:ℤ_[p])*toInteger z 1;
    toInteger z 2,(↑(firstUnit z)⁻¹ : ℤ_[p])+toInteger z 1*toInteger z 2],by
      simp [Matrix.det_fin_two,mul_add,mul_assoc]⟩

theorem slInteger_mod (z : ↥(tripleSource p)) :
    (red p).mapMatrix (slInteger z).val = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slInteger,firstUnit_mod,firstUnit_inv_mod,toInteger_mod]

theorem toInteger_coe (z : ↥(tripleSource p)) (i : Fin 3) :
    ((toInteger z i : ℤ_[p]) : ℚ_[p]) = z.val i := rfl

theorem slInteger_coe (z : ↥(tripleSource p)) :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (slInteger z).val = Jacobian.chart z.val := by
  ext i j
  change (((slInteger z).val i j) : ℚ_[p]) = _
  fin_cases i <;> fin_cases j <;>
    simp [slInteger,Jacobian.chart,coe_unit_inv,firstUnit_coe,toInteger_coe]

end TwoMarked.Covolume
