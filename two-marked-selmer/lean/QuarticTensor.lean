import QuarticTensorBase
import LocalLift

/-!
# The four quartic covariants

Each slot is handled by reordering rows and columns so it comes first.
The polynomial construction commutes with change of rings. In particular
an integral tensor gives integral quartics, with no parity restrictions.
-/

noncomputable section
namespace TwoMarked.QuarticGap

open Orbit Matrix

variable {K L : Type} [CommRing K] [CommRing L]

def swapPair (B : Mat K) : Mat K :=
  B.submatrix ![0,2,1,3] id

def orient (B : Mat K) (i : Fin 4) : Mat K :=
  ![B,swapPair B,Bᵀ,swapPair Bᵀ] i

def reroute (g : Fin 4 → Orbit.Small K) (i : Fin 4) : Fin 4 → Orbit.Small K :=
  ![g,![g 1,g 0,g 2,g 3],![g 2,g 3,g 0,g 1],![g 3,g 2,g 0,g 1]] i

/-- The binary quartic covariant of the i-th slot. -/
def quarticOf (B : Mat K) (i : Fin 4) : Q K := firstQuartic (orient B i)

theorem swapPair_left (L R : Orbit.Small K) (B : Mat K) :
    swapPair (pair L R * B) = pair R L * swapPair B := by
  ext i j
  change (pair L R * B) (![0,2,1,3] i) j = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> simp [swapPair, pair, lo, hi] <;> ring

theorem swapPair_right (B C : Mat K) : swapPair (B*C) = swapPair B * C := rfl

theorem orient_transform (g : Fin 4 → Orbit.Small K) (B : Mat K) (i : Fin 4) :
    orient (transform g B) i = transform (reroute g i) (orient B i) := by
  have ht : (transform g B)ᵀ = pair (g 2) (g 3) * Bᵀ * (pair (g 0) (g 1))ᵀ := by
    simp [transform, Matrix.mul_assoc]
  fin_cases i
  · rfl
  · change swapPair (pair (g 0) (g 1) * B * (pair (g 2) (g 3))ᵀ) = _
    rw [swapPair_right, swapPair_left]
    rfl
  · exact ht
  · change swapPair (transform g B)ᵀ = _
    rw [ht, swapPair_right, swapPair_left]
    rfl

theorem reroute_factor (g : Fin 4 → Orbit.Small K) (i : Fin 4) :
    factor (reroute g i) = factor g := by
  fin_cases i <;> simp [factor, reroute] <;> ring

omit [CommRing K] in
@[simp] theorem reroute_front (g : Fin 4 → Orbit.Small K) (i : Fin 4) :
    reroute g i 0 = g i := by fin_cases i <;> rfl

theorem transforms_quarticOf (g : Fin 4 → Orbit.Small K) (B : Mat K) (hg : factor g = 1)
    (i : Fin 4) : Transforms (g i) (quarticOf B i) (quarticOf (transform g B) i) := by
  simpa only [quarticOf, reroute_front, orient_transform] using
    transforms_firstQuartic (reroute g i) (orient B i) ((reroute_factor g i).trans hg)

def Q.map (f : Q K) (φ : K →+* L) : Q L := ⟨φ f.a, φ f.b, φ f.c, φ f.d, φ f.e⟩

def Quad.map (f : Quad K) (φ : K →+* L) : Quad L := ⟨φ f.a, φ f.b, φ f.c⟩

theorem map_slice (φ : K →+* L) (B : Mat K) (x y u v : K) :
    φ.mapMatrix (slice B x y u v) = slice (φ.mapMatrix B) (φ x) (φ y) (φ u) (φ v) := by
  ext i j
  simp [slice, unrow, Matrix.vecMul, dotProduct, Fin.sum_univ_four, row]

theorem map_leftQuad (φ : K →+* L) (B : Mat K) (u v : K) :
    (leftQuad B u v).map φ = leftQuad (φ.mapMatrix B) (φ u) (φ v) := by
  simp only [leftQuad, Quad.map, quad, map_sub, RingHom.map_det, map_slice, map_zero, map_one]

theorem map_firstQuartic (φ : K →+* L) (B : Mat K) :
    (firstQuartic B).map φ = firstQuartic (φ.mapMatrix B) := by
  have h : ∀ A M C : Quad K,
      (discrQuad A (qmid A M C) C).map φ =
        discrQuad (A.map φ) (qmid (A.map φ) (M.map φ) (C.map φ)) (C.map φ) := by
    intro A M C
    simp [Q.map, Quad.map, discrQuad, qmid, map_ofNat]
  simp [firstQuartic, h, map_leftQuad]

theorem map_quarticOf (φ : K →+* L) (B : Mat K) (i : Fin 4) :
    (quarticOf B i).map φ = quarticOf (φ.mapMatrix B) i := by
  have h : φ.mapMatrix (orient B i) = orient (φ.mapMatrix B) i := by
    fin_cases i <;> rfl
  rw [quarticOf, map_firstQuartic, h, quarticOf]

theorem map_disc (φ : K →+* L) (f : Q K) : φ (disc f) = disc (f.map φ) := by
  simp [disc, Q.map, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem integral_quarticOf {B : Mat ℚ_[p]} (h : LocalLift.integral B) (i : Fin 4) :
    Integral (quarticOf B i) := by
  let C : Mat ℤ_[p] := Matrix.of fun s t => ⟨B s t,h s t⟩
  let φ := algebraMap ℤ_[p] ℚ_[p]
  have hC : φ.mapMatrix C = B := rfl
  rw [← hC, ← map_quarticOf]
  let q := quarticOf C i
  exact ⟨q.a.property,q.b.property,q.c.property,q.d.property,q.e.property⟩

end TwoMarked.QuarticGap

#print axioms TwoMarked.QuarticGap.transforms_quarticOf
#print axioms TwoMarked.QuarticGap.integral_quarticOf

