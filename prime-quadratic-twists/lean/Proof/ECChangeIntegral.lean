import ECBase
import PrimeTwists.Fibre

/-!
# Recovering an integral change of coordinates

A difference of abscissas that survives reduction determines the square
of the scale. Integral closedness recovers the scale. A surviving
difference on the other side makes it a unit and determines the shear.
The two translations then follow from a single pair of coordinates.
-/

namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve IsLocalRing

section
variable {R L : Type} [CommRing R] [Field L]

private theorem solve_unit (ι : R →+* L) {a : R} (ha : IsUnit a) (z : L) (b : R)
    (e : ι b = z * ι a) : ∃ c : R, ι c = z := by
  refine ⟨b * ↑ha.unit⁻¹, ?_⟩
  rw [map_mul, e, mul_assoc, ← map_mul, ha.mul_val_inv, map_one, mul_one]

variable [IsLocalRing R] [Algebra R L] [IsFractionRing R L]
    [IsIntegrallyClosed R]

private theorem lift_change (C : VariableChange L) {I : Type} (x y X Y : I → R)
    (h : ∀ i, algebraMap R L (X i) = (C.u : L)^2 * algebraMap R L (x i) + C.r ∧
      algebraMap R L (Y i) = (C.u : L)^3 * algebraMap R L (y i) +
        C.s * ((C.u : L)^2 * algebraMap R L (x i)) + C.t)
    (hx : ∃ i j, residue R (x i) ≠ residue R (x j))
    (hX : ∃ i j, residue R (X i) ≠ residue R (X j)) :
    ∃ D : VariableChange R, D.map (algebraMap R L) = C := by
  let ι := algebraMap R L
  have hdiff (i j : I) : ι (X i - X j) = (C.u : L)^2 * ι (x i - x j) := by
    dsimp only [ι]
    rw [map_sub, map_sub, (h i).1, (h j).1, add_sub_add_right_eq_sub, mul_sub]
  obtain ⟨i,j,hij⟩ := hx
  have hxu : IsUnit (x i - x j) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact sub_ne_zero.mpr hij)
  obtain ⟨a, ha⟩ := solve_unit ι hxu _ _ (hdiff i j)
  have hint : _root_.IsIntegral R (C.u : L) :=
    IsIntegral.of_pow (by decide : 0 < 2) (ha ▸ isIntegral_algebraMap (x := a))
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨k,l,hkl⟩ := hX
  have hXu : IsUnit (X k - X l) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [map_sub]; exact sub_ne_zero.mpr hkl)
  have he : X k - X l = u^2 * (x k - x l) := by
    apply IsFractionRing.injective R L
    rw [map_mul, map_pow, hu]
    exact hdiff k l
  have hu' : IsUnit u := by
    rw [he] at hXu
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left hXu)
  obtain ⟨b,hb⟩ := solve_unit ι hXu C.s (Y k - Y l - u^3 * (y k - y l)) (by
    rw [hdiff, map_sub, map_sub, map_mul, map_pow, map_sub, map_sub]
    dsimp only [ι]
    rw [hu, (h k).2, (h l).2]
    ring)
  refine ⟨⟨hu'.unit, X i - u^2 * x i, b, Y i - (u^3 * y i + b * (u^2 * x i))⟩, ?_⟩
  ext : 1
  · exact Units.ext hu
  · change ι (X i - u^2 * x i) = C.r
    dsimp only [ι]
    rw [map_sub, map_mul, map_pow, hu, (h i).1, add_sub_cancel_left]
  · exact hb
  · change ι (Y i - (u^3 * y i + b * (u^2 * x i))) = C.t
    dsimp only [ι] at hb ⊢
    rw [map_sub, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, hu, hb,
      (h i).2, add_sub_cancel_left]

end

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p)

theorem change_integral (C : VariableChange Tate.K) {I : Type}
    (x y X Y : I → s.v.valuationSubring)
    (h : ∀ i, (X i : Tate.K) = (C.u : Tate.K)^2 * x i + C.r ∧
      (Y i : Tate.K) = (C.u : Tate.K)^3 * y i + C.s * ((C.u : Tate.K)^2 * x i) + C.t)
    (hx : ∃ i j, residue _ (x i) ≠ residue _ (x j))
    (hX : ∃ i j, residue _ (X i) ≠ residue _ (X j)) :
    ∃ D : VariableChange s.v.valuationSubring, D.map (algebraMap s.v.valuationSubring Tate.K) = C :=
  lift_change C x y X Y h hx hX

theorem change_residue (C : VariableChange Tate.K) (D : VariableChange s.v.valuationSubring)
    (hD : D.map (algebraMap s.v.valuationSubring Tate.K) = C) (x y X Y : s.v.valuationSubring)
    (h : (X : Tate.K) = (C.u : Tate.K)^2 * x + C.r ∧
      (Y : Tate.K) = (C.u : Tate.K)^3 * y + C.s * ((C.u : Tate.K)^2 * x) + C.t) :
    let r := residue s.v.valuationSubring
    let E := D.map r
    r X = (E.u : s.field)^2 * r x + E.r ∧
    r Y = (E.u : s.field)^3 * r y + E.s * ((E.u : s.field)^2 * r x) + E.t := by
  subst C
  let R := s.v.valuationSubring
  have hx : X = (D.u : R)^2 * x + D.r := by
    apply IsFractionRing.injective R Tate.K
    rw [map_add, map_mul, map_pow]
    exact h.1
  have hy : Y = (D.u : R)^3 * y + D.s * ((D.u : R)^2 * x) + D.t := by
    apply IsFractionRing.injective R Tate.K
    simp only [map_add, map_mul, map_pow]
    exact h.2
  rw [hx, hy]
  simp only [map_add, map_mul, map_pow]
  exact ⟨rfl,rfl⟩

#print axioms change_integral
#print axioms change_residue
end PrimeTwists.Elliptic.Specialize
