import BidegreeGlobal

/-!
# Image of a short dual matrix of rank two

The array of second minors has rank one by the determinantal
relations. Factoring it *over the integers* gives a primitive Plücker
array and an integer scalar containing the entire p² factor.
-/

namespace TwoMarked.Bidegree

open Finset Matrix
abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ
abbrev Pair := Fin 4 × Fin 4

def slots : Fin 4 ≃ Slot := (finProdFinEquiv (m:=2) (n:=2)).symm

def mat (z : Form) : Mat := (asMatrix z).submatrix slots slots
lemma mat_symm (z : Form) : (mat z).IsSymm := (symmetric z).submatrix slots
lemma mat_trace (z : Form) : mat z 0 3 = mat z 1 2 := by rfl

def minors (A : Mat) : Matrix Pair Pair ℤ := .of fun i j =>
  A i.1 j.1 * A i.2 j.2 - A i.2 j.1 * A i.1 j.2

def Low (A : Mat) : Prop := ∀ r s : Fin 3 → Fin 4, (A.submatrix r s).det = 0

variable {A : Mat} {s t : Pair}

lemma minors_symm (h : A.IsSymm) : (minors A).IsSymm := by
  ext i j
  change minors A j i = minors A i j
  simp only [minors,of_apply,h.apply i.1 j.1,h.apply i.2 j.1,h.apply i.1 j.2,h.apply i.2 j.2]
  ring

lemma expand_low (h : Low A) (s t : Pair) (i j : Fin 4) :
    minors A s t * A i j =
      minors A (i,s.2) t * A s.1 j + minors A (s.1,i) t * A s.2 j := by
  have hd := h ![s.1,s.2,i] ![t.1,t.2,j]
  rw [Matrix.det_fin_three] at hd
  simp at hd
  simp only [minors,of_apply]
  linear_combination hd

lemma plucker_minor (A : Mat) (t : Pair) (i j k l : Fin 4) :
    minors A (i,j) t * minors A (k,l) t =
      minors A (i,k) t * minors A (j,l) t - minors A (i,l) t * minors A (j,k) t := by
  simp only [minors,of_apply]
  ring

lemma minors_rank_one (h : Low A) (hp : minors A s t ≠ 0) (i j : Pair) :
    minors A s t * minors A i j = minors A i t * minors A s j := by
  have he (k : Fin 4) :
      minors A s t * minors A (i.1,k) j =
        minors A (i.1,s.2) t * minors A (s.1,k) j +
          minors A (s.1,i.1) t * minors A (s.2,k) j := by
    have h₀ := expand_low h s t i.1 j.1
    have h₁ := expand_low h s t i.1 j.2
    simp only [minors,of_apply] at h₀ h₁ ⊢
    linear_combination A k j.2 * h₀ - A k j.1 * h₁
  have he' (k : Fin 4) :
      minors A s t * minors A (k,i.2) j =
        minors A (i.2,s.2) t * minors A (k,s.1) j +
          minors A (s.1,i.2) t * minors A (k,s.2) j := by
    have h₀ := expand_low h s t i.2 j.1
    have h₁ := expand_low h s t i.2 j.2
    simp only [minors,of_apply] at h₀ h₁ ⊢
    linear_combination A k j.1 * h₁ - A k j.2 * h₀
  have h₀ := he' s.1
  have h₁ := he' s.2
  have h₂ : minors A (s.1,s.1) j = 0 := by simp [minors]
  have h₃ : minors A (s.2,s.2) j = 0 := by simp [minors]
  have h₄ : minors A (s.2,s.1) j = -minors A s j := by simp [minors]
  rw [h₂] at h₀
  rw [h₃,h₄] at h₁
  apply mul_left_cancel₀ hp
  have h₅ := plucker_minor A t i.1 s.1 s.2 i.2
  have h₆ : minors A (i.1,s.1) t = -minors A (s.1,i.1) t := by simp [minors]
  have h₇ : minors A (s.2,i.2) t = -minors A (i.2,s.2) t := by simp [minors]
  rw [h₆,h₇] at h₅
  linear_combination minors A s t * he i.2 + minors A (i.1,s.2) t * h₀ +
    minors A (s.1,i.1) t * h₁ - minors A s j * h₅

lemma divisor_primitive {ι : Type} [Fintype ι] {u : ι → ℤ} {a b : ℤ}
    (hg : univ.gcd u = 1) (hd : ∀ i, a ∣ b * u i) : a ∣ b := by
  have h : a ∣ univ.gcd (fun i => b * u i) := dvd_gcd fun i _ => hd i
  rwa [Finset.gcd_mul_left,hg,mul_one,dvd_normalize_iff] at h

def OnPlane (w : Array4) (v : Normal) : Prop :=
  ∀ a b i, w a b * v i = w i b * v a + w a i * v b

def Supported (w : Array4) (A : Mat) : Prop :=
  ∀ j, OnPlane w (fun i => A i j)

lemma minors_supported {w : Array4} (h : Low A) {k : ℤ}
    (hne : minors A s t ≠ 0)
    (he : ∀ i j : Pair, minors A i j = k * w i.1 i.2 * w j.1 j.2) :
    Supported w A := by
  have hk : k * w t.1 t.2 ≠ 0 := by
    intro h₁
    apply hne
    rw [he, mul_right_comm,h₁, zero_mul]
  intro j a b i
  have hh := expand_low h (a,b) t i j
  simp only [he] at hh
  apply mul_left_cancel₀ hk
  linear_combination hh

lemma minors_plucker {w : Array4} {k : ℤ} (hne : minors A s t ≠ 0)
    (he : ∀ i j : Pair, minors A i j = k * w i.1 i.2 * w j.1 j.2) :
    Skew w ∧ Plucker w := by
  have hk : k * w t.1 t.2 ≠ 0 := by
    intro h₁
    apply hne
    rw [he,mul_right_comm,h₁,zero_mul]
  constructor
  · intro i j
    have hh : minors A (i,j) t = -minors A (j,i) t := by simp [minors]
    simp only [he] at hh
    apply mul_left_cancel₀ hk
    linear_combination hh
  · intro i j r l
    have hh := plucker_minor A t i j r l
    simp only [he] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination hh

lemma minors_dvd {p R : ℕ} [NeZero p] {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y R) (i j : Pair) :
    (p:ℤ)^2 ∣ minors (mat z) i j := by
  have hd := short_minor_dvd hz (by decide : 1 ≤ 2)
    ![slots i.1,slots i.2] ![slots j.1,slots j.2]
  rw [Matrix.det_fin_two] at hd
  simpa [minors,mat,mul_comm] using hd

theorem plane_decompose {p R : ℕ} [NeZero p] {x y : ℤ} {z : Form}
    (hz : z ∈ shortDual p x y R)
    (h : Low (mat z)) (hne : minors (mat z) s t ≠ 0) :
    ∃ w : Array4, ∃ k : ℤ, k ≠ 0 ∧ (p:ℤ)^2 ∣ k ∧
      univ.gcd (fun i : Pair => w i.1 i.2) = 1 ∧
      Skew w ∧ Plucker w ∧ Supported w (mat z) ∧
      ∀ i j : Pair, minors (mat z) i j = k * w i.1 i.2 * w j.1 j.2 := by
  obtain ⟨u,k,hk,hg,he⟩ := symmetric_decompose (minors_symm (mat_symm z)) hne
    (minors_rank_one h hne)
  let w : Array4 := fun i j => u (i,j)
  have he' : ∀ i j : Pair, minors (mat z) i j = k * w i.1 i.2 * w j.1 j.2 := he
  obtain ⟨hw,hp⟩ := minors_plucker hne he'
  refine ⟨w,k,hk,?_,hg,hw,hp,minors_supported h hne he',he'⟩
  apply divisor_primitive hg
  intro i
  apply divisor_primitive hg
  intro j
  rw [←he]
  exact minors_dvd hz i j

end TwoMarked.Bidegree
