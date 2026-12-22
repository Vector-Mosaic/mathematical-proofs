import BidegreeFlags

/-!
# The two-dimensional trace cut on a plane

The identities here also control differences, without introducing
Euclidean measure on the plane.
-/

namespace TwoMarked.Bidegree

open Finset Matrix

def q (v : Normal) : ℤ := v 0 * v 3 - v 1 * v 2
def polar (u v : Normal) : ℤ := u 0*v 3 + v 0*u 3 - u 1*v 2 - v 1*u 2

def col (w : Array4) (i : Fin 4) : Normal := fun j => w j i
def row (w : Array4) (i : Fin 4) : Normal := w i

variable {w : Array4} {a b : Fin 4}

lemma q_on_plane (v : Normal) (hv : OnPlane w v) (a b : Fin 4) :
    w a b ^ 2 * q v = q (col w b) * v a ^ 2 + polar (col w b) (row w a) * v a * v b +
      q (row w a) * v b ^ 2 := by
  unfold q polar col row
  rw [show w a b ^ 2 * (v 0 * v 3 - v 1 * v 2) =
    (w a b*v 0)*(w a b*v 3) - (w a b*v 1)*(w a b*v 2) by ring,
    hv a b 0,hv a b 1,hv a b 2,hv a b 3]
  ring

lemma rows_on_plane (hw : Skew w) (hp : Plucker w) (i : Fin 4) : OnPlane w (w i) := by
  intro a b j
  rw [hp a b i j, hw i b, hw i a, hw b j]
  ring

lemma rows_sum_on_plane (hw : Skew w) (hp : Plucker w) (i j : Fin 4) :
    OnPlane w (w i + w j) := by
  intro a b k
  simp only [Pi.add_apply]
  linear_combination rows_on_plane hw hp i a b k + rows_on_plane hw hp j a b k

lemma trace_nondegenerate {B : ℕ} (hw : planeSize w B) (hx : Xnonzero w) (hy : Ynonzero w)
    (hpiv : w a b ≠ 0) :
    q (col w b) ≠ 0 ∨ polar (col w b) (row w a) ≠ 0 ∨ q (row w a) ≠ 0 := by
  obtain ⟨hsk,hpl,_,_⟩ := hw
  by_contra! hzero
  obtain ⟨h₁,h₂,h₃⟩ := hzero
  have hq (v : Normal) (hv : OnPlane w v) : q v = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 hpiv)
    rw [q_on_plane v hv,h₁,h₂,h₃]
    ring
  have hrow (i : Fin 4) := hq (w i) (rows_on_plane hsk hpl i)
  have hpol (i j : Fin 4) : polar (w i) (w j) = 0 := by
    have hs := hq (w i+w j) (rows_sum_on_plane hsk hpl i j)
    have hi := hrow i
    have hj := hrow j
    simp only [q,Pi.add_apply] at hs hi hj
    unfold polar
    linear_combination hs - hi - hj
  have ht := hrow 0
  simp [q,diag_zero hsk] at ht
  by_cases h01 : w 0 1 ≠ 0
  · have h02 := ht.resolve_left h01
    have h13 := hrow 1
    have hh := hpol 0 1
    simp [q,polar,diag_zero hsk,hsk 1 0,h02,h01] at h13 hh
    have h12 : w 1 2 + w 0 3 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left h01
      linarith
    exact hy.elim (fun h => h h02) (fun h => h.elim (fun h => h h12) (fun h => h h13))
  push Not at h01
  by_cases h02 : w 0 2 ≠ 0
  · have h23 := hrow 2
    have hh := hpol 0 2
    simp [q,polar,diag_zero hsk,hsk 2 0,hsk 2 1,h02,h01] at h23 hh
    have h12 : w 1 2 - w 0 3 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left h02
      linarith
    exact hx.elim (fun h => h h01) (fun h => h.elim (fun h => h h12) (fun h => h h23))
  push Not at h02
  have h03 : w 0 3 = 0 := by
    have hh := hpol 0 3
    simp [polar,diag_zero hsk,hsk 3 0,h01,h02] at hh
    exact hh
  have h12 : w 1 2 = 0 := by
    have hh := hpol 1 2
    simp [polar,diag_zero hsk,hsk 1 0,hsk 2 0,hsk 2 1,h01,h02] at hh
    exact hh
  have h13 : w 1 3 ≠ 0 := by simpa [Ynonzero,h02,h12,h03] using hy
  have h23 : w 2 3 ≠ 0 := by simpa [Xnonzero,h01,h12,h03] using hx
  have hh := hrow 3
  simp [q,diag_zero hsk,hsk 3 1,hsk 3 2,h13,h23] at hh


lemma support_block {A : Mat} (hs : A.IsSymm) (h : Supported w A) (a b i j : Fin 4) :
    w a b ^2 * A i j = w i b * w j b * A a a +
      (w i b * w a j + w a i * w j b) * A a b + w a i * w a j * A b b := by
  have hj₁ := h a a b j
  have hj₂ := h b a b j
  dsimp only at hj₁ hj₂
  rw [hs.apply a j,hs.apply a b] at hj₁
  rw [hs.apply b j] at hj₂
  linear_combination w a b * h j a b i + w i b * hj₁ + w a i * hj₂

def planeCut (w : Array4) (a b : Fin 4) : Triple :=
  ![q (col w b),polar (col w b) (row w a),q (row w a)]

def block (A : Mat) (a b : Fin 4) : Triple := ![A a a, A a b, A b b]

lemma supported_cut {z : Form} (h : Supported w (mat z)) (a b : Fin 4) :
    ∑ i, planeCut w a b i * block (mat z) a b i = 0 := by
  have h₁ := support_block (mat_symm z) h a b 0 3
  have h₂ := support_block (mat_symm z) h a b 1 2
  rw [mat_trace] at h₁
  simp [Fin.sum_univ_three,planeCut,block,q,polar,row,col]
  linear_combination h₂ - h₁

lemma planeCut_nonzero {B : ℕ} (hw : planeSize w B) (hx : Xnonzero w) (hy : Ynonzero w)
    (hpiv : w a b ≠ 0) : ∃ i, planeCut w a b i ≠ 0 := by
  rcases trace_nondegenerate hw hx hy hpiv with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.trace_nondegenerate
