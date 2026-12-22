import SingularFlagsBasic
import GlueGroup
import TauCeti.RingTheory.AdicCompletion.Newton

/-! # Hensel centering of simultaneous polar equations

Translate the four affine coordinates by a vector x. The new singleton
coefficients are the first derivatives at x. Their linear part is the
Hessian of the original tensor. Terms of higher degree gain a power
of p in the residue class of zero, giving a uniform Newton step. -/

noncomputable section

namespace TwoMarked.NodalLift

open Orbit Matrix SingularFlags

variable {R : Type} [CommRing R]

def shear (x : R) : Orbit.Small R := !![1,x;0,1]

def translation (x : Fin 4 → R) : G' R :=
  ⟨fun i => shear (x i), by simp [factor, shear, Matrix.det_fin_two]⟩

theorem pair_shear (x y : R) :
    pair (shear x) (shear y) = !![1,y,x,x*y;0,1,0,x;0,0,1,y;0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair, shear, hi, lo]

def singles (B : Mat R) : Fin 4 → R := ![B 2 0, B 1 0, B 0 2, B 0 1]

theorem singles_eq_zero_iff (B : Mat R) :
    singles B = 0 ↔ B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0 := by
  simp [funext_iff, Fin.forall_fin_succ, singles]

def polar (B : Mat R) (x : Fin 4 → R) : Fin 4 → R := singles (translation x • B)

theorem polar_zero (B : Mat R) : polar B 0 = singles B := by
  have hz : translation (0 : Fin 4 → R) = 1 := by
    ext i j k
    fin_cases j <;> fin_cases k <;> simp [translation, shear]
  rw [polar, hz, one_smul]

private def remainder (a b c d x y z : R) : R := a*x*y + b*x*z + c*y*z + d*x*y*z

private def high (B : Mat R) (x : Fin 4 → R) : Fin 4 → R :=
  ![remainder (B 3 2) (B 3 1) (B 2 3) (B 3 3) (x 1) (x 2) (x 3),
    remainder (B 3 2) (B 3 1) (B 1 3) (B 3 3) (x 0) (x 2) (x 3),
    remainder (B 3 2) (B 2 3) (B 1 3) (B 3 3) (x 0) (x 1) (x 3),
    remainder (B 3 1) (B 2 3) (B 1 3) (B 3 3) (x 0) (x 1) (x 2)]

private theorem polar_expansion (B : Mat R) (x : Fin 4 → R) :
    polar B x = singles B + (hessian B) *ᵥ x + high B x := by
  simp only [polar, G'.smul_def, translation, transform, pair_shear]
  funext i
  fin_cases i <;>
    simp [singles, Matrix.mul_apply, hessian, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      high, remainder] <;> ring

private theorem product_diff {π : R} {m : ℕ} {x x' y y' : R}
    (hx : π ∣ x) (hy' : π ∣ y') (dx : π^m ∣ x'-x) (dy : π^m ∣ y'-y) :
    π^(m+1) ∣ x'*y'-x*y := by
  rw [show x'*y'-x*y = (x'-x)*y'+(y'-y)*x by ring, pow_succ]
  exact dvd_add (mul_dvd_mul dx hy') (mul_dvd_mul dy hx)

private theorem remainder_diff {π : R} {m : ℕ} (a b c d : R)
    {x x' y y' z z' : R} (hx : π ∣ x) (hy : π ∣ y)
    (hy' : π ∣ y') (hz' : π ∣ z')
    (dx : π^m ∣ x'-x) (dy : π^m ∣ y'-y) (dz : π^m ∣ z'-z) :
    π^(m+1) ∣ remainder a b c d x' y' z' - remainder a b c d x y z := by
  have hxy := product_diff hx hy' dx dy
  have hxz := product_diff hx hz' dx dz
  have hyz := product_diff hy hz' dy dz
  have hxyz := product_diff (dvd_mul_of_dvd_left hx y) hz'
    ((pow_dvd_pow π (Nat.le_succ m)).trans hxy) dz
  unfold remainder
  rw [show a*x'*y' + b*x'*z' + c*y'*z' + d*x'*y'*z' - (a*x*y + b*x*z + c*y*z + d*x*y*z)
    = a*(x'*y'-x*y) + b*(x'*z'-x*z) + c*(y'*z'-y*z) + d*(x'*y'*z'-x*y*z) by ring]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hxy _) (dvd_mul_of_dvd_right hxz _))
    (dvd_mul_of_dvd_right hyz _)) (dvd_mul_of_dvd_right hxyz _)

theorem polar_congruence (B : Mat R) {π : R} {m : ℕ}
    {x y : Fin 4 → R} (hx : ∀ i, π ∣ x i) (hy : ∀ i, π ∣ y i)
    (hd : ∀ i, π^m ∣ y i - x i) (i : Fin 4) :
    π^(m+1) ∣ polar B y i - polar B x i - ((hessian B) *ᵥ (y - x)) i := by
  have h : polar B y - polar B x - (hessian B) *ᵥ (y-x) = high B y - high B x := by
    rw [polar_expansion, polar_expansion, Matrix.mulVec_sub]
    abel
  change π^(m+1) ∣ (polar B y - polar B x - (hessian B) *ᵥ (y - x)) i
  rw [h, Pi.sub_apply]
  fin_cases i <;> simp [high] <;>
    exact remainder_diff _ _ _ _ (hx _) (hx _) (hy _) (hy _) (hd _) (hd _) (hd _)


/-- For any complete local base with principal maximal ideal, the simultaneous
polar equations have one solution in the specified residue class. -/
theorem lift_polar (π : R) [IsAdicComplete (Ideal.span {π}) R] (B : Mat R)
    (hM : IsUnit (hessian B).det) (hs : ∀ i, π ∣ singles B i) :
    ∃! x : Fin 4 → R, (∀ i, π ∣ x i) ∧ singles (translation x • B) = 0 := by
  have h₀ : ∀ i, π ∣ polar B 0 i := by rw [polar_zero]; exact hs
  have h := TauCeti.IsAdicComplete.existsUnique_eq_zero_of_isUnit_det π (polar B) hM 0 h₀
    (fun x y hx hy _ _ hd i =>
      polar_congruence B (by simpa using hx) (by simpa using hy) hd i)
  simpa [polar] using h

variable {p : ℕ} [Fact p.Prime]

theorem red_zero (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem red_unit (x : ℤ_[p]) : PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal]

theorem red_norm (x : ℤ_[p]) : PadicInt.toZMod x ≠ 0 ↔ ‖(x : ℚ_[p])‖ = 1 := by
  rw [red_unit, PadicInt.isUnit_iff, PadicInt.norm_def]

theorem red_small (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ ‖(x : ℚ_[p])‖ < 1 := by
  rw [red_zero, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def]

theorem map_singles {S : Type} [CommRing S] (φ : R →+* S) (B : Mat R) (i : Fin 4) :
    φ (singles B i) = singles (φ.mapMatrix B) i := by
  fin_cases i <;> rfl

theorem map_hessian {S : Type} [CommRing S] (φ : R →+* S) (B : Mat R) :
    φ.mapMatrix (hessian B) = hessian (φ.mapMatrix B) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian]

theorem center {B : Mat ℤ_[p]} (hc : Centered (PadicInt.toZMod.mapMatrix B))
    (hh : (hessian (PadicInt.toZMod.mapMatrix B)).det ≠ 0) :
    ∃ g : G' ℤ_[p], singles (g • B) = 0 ∧
      PadicInt.toZMod.mapMatrix (g • B) = PadicInt.toZMod.mapMatrix B := by
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hu : IsUnit (hessian B).det := by
    rw [← red_unit, RingHom.map_det, map_hessian]
    exact hh
  have hs : ∀ i, (p : ℤ_[p]) ∣ singles B i := by
    intro i
    rw [← red_zero, map_singles, (singles_eq_zero_iff _).mpr hc.2]
    rfl
  obtain ⟨x, ⟨hx,hx'⟩, -⟩ := lift_polar (p : ℤ_[p]) B hu hs
  have h₀ (i) := (red_zero _).mpr (hx i)
  have h₁ : G'.map PadicInt.toZMod (translation x) = 1 := by
    ext i j k
    rw [G'.val_map]
    fin_cases j <;> fin_cases k <;> simp [translation, shear, h₀]
  exact ⟨translation x, hx', by rw [G'.map_smul, h₁, one_smul]⟩

end TwoMarked.NodalLift
