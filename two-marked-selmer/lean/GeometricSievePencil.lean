import SingularFlagsBasic

/-!
# A squarefree test pencil for the four-slot discriminant

The two coefficient matrices below give a degree-24 restriction. A
Bézout witness in characteristic five proves that its discriminant is
nonzero. Everything is checked by polynomial identities.
-/

noncomputable section
open Polynomial

namespace TwoMarked.GeometricSieve

open Orbit SingularFlags
variable {R : Type} [CommRing R]

def direction (R : Type) [CommRing R] : Mat R :=
  !![1,0,0,1; 0,1,-1,0; 0,-2,-1,0; -1,0,0,1]

def offset (R : Type) [CommRing R] : Mat R :=
  !![0,1,1,0; 2,0,0,-1; 1,0,0,-1; 0,1,-1,0]


def pencil (B D : Mat R) : R[X] :=
  delta (C.mapMatrix B + (X:R[X]) • C.mapMatrix D)

set_option maxHeartbeats 1200000 in
private lemma pencilQuartic (x : R) :
    QuarticGap.firstQuartic (offset R + x • direction R) =
    ⟨-8 + 13*x^2 - 4*x^4, 38*x - 34*x^3, 5 - 72*x^2 + 13*x^4,
      2*x + 50*x^3, 4 + 5*x^2 - 8*x^4⟩ := by
  ext <;> simp [QuarticGap.firstQuartic, QuarticGap.discrQuad, QuarticGap.qmid,
    QuarticGap.leftQuad, QuarticGap.quad, QuarticGap.slice, QuarticGap.unrow,
    QuarticGap.row, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    coord, direction, offset] <;> ring

private def poly (x : R) : R :=
  2 + x^2 + 3*x^8 + 2*x^10 + 4*x^14 + 3*x^20 + 4*x^22 + 2*x^24

private def correction (x : R) : R :=
  -2397082 - 4094669*x^2 - 22243840*x^4 + 75073536*x^6 + 145855385*x^8 -
    171072922*x^10 - 354666496*x^12 + 7232716*x^14 + 294235648*x^16 +
    199789056*x^18 + 51516313*x^20 + 4947148*x^22 + 172134*x^24

set_option maxHeartbeats 4000000 in
private lemma pencilIdentity (x : R) :
    delta (offset R + x • direction R) = poly x + 5 * correction x := by
  rw [delta, pencilQuartic]
  simp only [QuarticGap.disc, poly, correction]
  ring

variable {S : Type} [CommRing S]

lemma pencil_map (φ : R →+* S) (B D : Mat R) :
    (pencil B D).map φ = pencil (φ.mapMatrix B) (φ.mapMatrix D) := by
  change (mapRingHom φ) (delta _) = _
  rw [map_delta, pencil]
  congr 1
  ext i j : 1
  change ((C (B i j) + X * C (D i j)).map φ) = C (φ (B i j)) + X*C (φ (D i j))
  rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X]

lemma direction_map (φ : R →+* S) : φ.mapMatrix (direction R) = direction S := by
  ext i j
  change φ (direction R i j) = _
  fin_cases i <;> fin_cases j <;> simp [direction, map_ofNat]

lemma offset_map (φ : R →+* S) : φ.mapMatrix (offset R) = offset S := by
  ext i j
  change φ (offset R i j) = _
  fin_cases i <;> fin_cases j <;> simp [offset,map_ofNat]

lemma five_zero : (5 : (ZMod 5)[X]) = 0 := by
  have h : (5 : ZMod 5) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C (R:=ZMod 5)) h

private lemma modFive :
    pencil (offset (ZMod 5)) (direction (ZMod 5)) = poly X := by
  rw [pencil, direction_map, offset_map, pencilIdentity, five_zero, zero_mul, add_zero]

private def derivPoly (x : R) : R := 2*x + 4*x^7 + x^13 + 3*x^21 + 3*x^23

private lemma derivative_modFive : derivative (poly X : (ZMod 5)[X]) = derivPoly X := by
  calc
    _ = derivPoly X + 5 * (4*X^7 + 4*X^9 + 11*X^13 + 12*X^19 + 17*X^21 + 9*X^23) := by
      simp [poly, derivPoly, derivative_pow,map_ofNat]
      ring
    _ = _ := by rw [five_zero, zero_mul, add_zero]

set_option maxHeartbeats 900000 in
private lemma bezout : IsCoprime (poly X : (ZMod 5)[X]) (derivPoly X) := by
  refine ⟨3 + 2*X^2 + 4*X^10 + 2*X^14 + 4*X^16 + 3*X^22,
          4*X + 4*X^3 + 2*X^9 + X^11 + 4*X^19 + 3*X^21 + 3*X^23,?_⟩
  calc
    _ = 1 + 5 * (1+3*X^2+2*X^4+5*X^8+8*X^10+2*X^12+4*X^14+6*X^16+
        4*X^18+5*X^20+10*X^22+16*X^24+8*X^26+4*X^28+11*X^30+
        7*X^32+4*X^34+7*X^36+4*X^38+4*X^40+6*X^42+6*X^44+3*X^46) := by
      unfold poly derivPoly
      ring
    _ = _ := by rw [five_zero, zero_mul, add_zero]

theorem testPencil :
    let p := pencil (offset (ZMod 5)) (direction (ZMod 5))
    p.resultant (derivative p) 24 23 ≠ 0 := by
  dsimp only
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [modFive, derivative_modFive]
  have hd : (poly (X : (ZMod 5)[X])).natDegree = 24 := by
    unfold poly
    compute_degree!
  have hg : (derivPoly (X : (ZMod 5)[X])).natDegree = 23 := by
    unfold derivPoly
    compute_degree!
  rw [← hd, ← hg]
  exact resultant_ne_zero _ _ bezout

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.testPencil
