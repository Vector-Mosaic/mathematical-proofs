import BidegreeTrace

/-!
# Separation in a plane chart
-/

namespace TwoMarked.Bidegree

open Finset Matrix

def primPlane (w : Array4) : Prop := univ.gcd (fun i : Pair => w i.1 i.2) = 1

variable {A : Mat} {w : Array4} {p R : ℕ} {x y : ℤ} {z : Form}

lemma supported_minors (hw : Skew w) (h : Supported w A) (i j r : Pair) :
    w r.1 r.2 * minors A i j = w i.1 i.2 * minors A r j := by
  have h₁ := h j.1 r.1 r.2 i.1
  have h₂ := h j.1 r.1 r.2 i.2
  have h₃ := h j.2 i.1 i.2 r.2
  have h₄ := h j.2 i.1 i.2 r.1
  rw [hw r.2 i.2] at h₃
  rw [hw i.1 r.1] at h₄
  simp only [minors,of_apply]
  linear_combination A i.2 j.2 * h₁ - A i.1 j.2 * h₂ - A r.1 j.1 * h₃ + A r.2 j.1 * h₄

lemma supported_pivot (hs : A.IsSymm) (hw : Skew w)
    (h : Supported w A) (i j r : Pair) :
    (w r.1 r.2)^2 * minors A i j = minors A r r * w i.1 i.2 * w j.1 j.2 := by
  rw [sq,mul_assoc, supported_minors hw h i j r, ← (minors_symm hs).apply r j,
    mul_left_comm, supported_minors hw h j r r]
  ring

lemma pivot_dvd [NeZero p] (hz : z ∈ shortDual p x y R) (hw : Skew w)
    (h : Supported w (mat z)) (hg : primPlane w) (r : Pair) :
    (p:ℤ)^2 * (w r.1 r.2)^2 ∣ minors (mat z) r r := by
  unfold primPlane at hg
  apply divisor_primitive hg
  intro i
  apply divisor_primitive hg
  intro j
  rw [← supported_pivot (mat_symm z) hw h, mul_comm ((p:ℤ)^2)]
  exact mul_dvd_mul_left _ (minors_dvd hz i j)

lemma mat_nonzero_minor (hp : p.Prime) (hx : Balanced p x) (hy : Balanced p y)
    (hz : z ∈ shortDual p x y (2 * dualRadius p)) (hne : z ≠ 0) :
    ∃ i j, minors (mat z) i j ≠ 0 := by
  obtain ⟨i,j,k,l,h⟩ := exists_nonzero_minor hp hx hy hz hne
  refine ⟨(slots.symm i,slots.symm k),(slots.symm j,slots.symm l),?_⟩
  simpa [minors,mat,sub_ne_zero] using h

theorem pivot_large (hp : p.Prime) (hx : Balanced p x) (hy : Balanced p y)
    (hz : z ∈ shortDual p x y (2 * dualRadius p)) (hne : z ≠ 0)
    (hw : Skew w) (h : Supported w (mat z)) (hg : primPlane w)
    (r : Pair) (hr : w r.1 r.2 ≠ 0) :
    (p:ℤ)^2 * (w r.1 r.2)^2 ≤ |minors (mat z) r r| := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn : minors (mat z) r r ≠ 0 := by
    intro h₀
    obtain ⟨i,j,hij⟩ := mat_nonzero_minor hp hx hy hz hne
    apply (mul_ne_zero (pow_ne_zero 2 hr) hij)
    rw [supported_pivot (mat_symm z) hw h i j r,h₀,zero_mul,zero_mul]
  exact Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr (pivot_dvd hz hw h hg r))


lemma dual_mono {T : ℕ} (hz : z ∈ shortDual p x y R) (ht : R ≤ T) :
    z ∈ shortDual p x y T :=
  mem_dual.mpr ⟨fun i => ((mem_dual.mp hz).1 i).trans (by exact_mod_cast ht),
    (mem_dual.mp hz).2⟩

lemma dual_sub {v : Form} (hz : z ∈ shortDual p x y R) (hv : v ∈ shortDual p x y R) :
    z-v ∈ shortDual p x y (2*R) := by
  obtain ⟨hs,a,b,c,h₁⟩ := mem_dual.mp hz
  obtain ⟨ht,d,e,f,h₂⟩ := mem_dual.mp hv
  apply mem_dual.mpr
  refine ⟨?_,a-d,b-e,c-f,?_⟩
  · intro i
    rw [Pi.sub_apply,Nat.cast_mul,Nat.cast_ofNat,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hs i) (ht i))
  · have hd : linearVec p x y (a-d) (b-e) (c-f) =
        linearVec p x y a b c - linearVec p x y d e f := by
      funext i
      simp only [linearVec,Pi.sub_apply]
      ring
    rw [hd,reduce_sub,reduce_sub,h₁,h₂]

lemma support_sub {v : Form} (hz : Supported w (mat z)) (hv : Supported w (mat v)) :
    Supported w (mat (z-v)) := by
  intro j a b i
  change w a b * (mat z i j-mat v i j) = w i b * (mat z a j - mat v a j) +
    w a i * (mat z b j - mat v b j)
  linear_combination hz j a b i - hv j a b i

lemma pivot_upper {a b : Fin 4} {T : ℕ}
    (h : ∀ i, |block (mat z) a b i| ≤ (T:ℤ)) :
    |minors (mat z) (a,b) (a,b)| ≤ 2*(T:ℤ)^2 := by
  have h₀ : |mat z a a| ≤ (T:ℤ) := h 0
  have h₁ : |mat z a b| ≤ (T:ℤ) := h 1
  have h₂ : |mat z b b| ≤ (T:ℤ) := h 2
  simp only [minors,of_apply,(mat_symm z).apply a b]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,pow_two]
  gcongr

lemma block_bound (hz : z ∈ shortDual p x y R) (a b : Fin 4) :
    ∀ i, |block (mat z) a b i| ≤ (R:ℤ) := by
  intro i
  fin_cases i
  · exact mat_bound hz a a
  · exact mat_bound hz a b
  · exact mat_bound hz b b

theorem plane_separation (hp : p.Prime) (hx : Balanced p x) (hy : Balanced p y)
    (hR : R ≤ dualRadius p)
    {v : Form} (hz : z ∈ shortDual p x y R) (hv : v ∈ shortDual p x y R)
    (hw : Skew w) (hg : primPlane w)
    (hs : Supported w (mat z)) (ht : Supported w (mat v))
    (a b : Fin 4) (hr : w a b ≠ 0) (T : ℕ)
    (hd : ∀ i, |block (mat z) a b i - block (mat v) a b i| ≤ (T:ℤ))
    (he : 2 * (T:ℤ)^2 < (p:ℤ)^2 * w a b ^2) :
    z = v := by
  by_contra hne
  have h₁ : z-v ∈ shortDual p x y (2*dualRadius p) :=
    dual_mono (dual_sub hz hv) (Nat.mul_le_mul_left _ hR)
  have h₂ := pivot_large hp hx hy h₁ (sub_ne_zero.mpr hne) hw (support_sub hs ht) hg (a,b) hr
  have h₃ : ∀ i, |block (mat (z-v)) a b i| ≤ (T:ℤ) := by
    intro i
    fin_cases i
    · exact hd 0
    · exact hd 1
    · exact hd 2
  exact he.not_ge (h₂.trans (pivot_upper h₃))

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.pivot_large
#print axioms TwoMarked.Bidegree.plane_separation
