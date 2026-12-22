import IncidenceRoot
import IncidenceProjection

/-!
# Small binary pencils and exceptional primes

For two integral matrix slices M,N the quadratic is twice the
determinant of the two contractions. The hypotheses are stated in an
arbitrary projective frame over the prime field. The integer certificate
does not depend on that frame.
-/
namespace TwoMarked.Incidence.Pencil
open TwoMarked.Flags
open scoped Classical
noncomputable section

abbrev Mat := Fin 2 → Fin 2 → ℤ
abbrev V (p : ℕ) := Fin 2 → ZMod p

def coeff (M N : Mat) (i j : Fin 2) : ℤ :=
  M i 0*N j 1 - M i 1*N j 0 + M j 0*N i 1 - M j 1*N i 0

def test (M N : Mat) : ℤ := coeff M N 0 0 * coeff M N 1 1 - (coeff M N 0 1)^2

variable {p : ℕ}

def reduce (x : Row) : V p := fun i => (x i : ZMod p)

def bil (M : Mat) (x y : V p) : ZMod p :=
  (x 0*M 0 0 + x 1*M 1 0) * y 0 + (x 0*M 0 1 + x 1*M 1 1) * y 1

def wedge (x y : V p) : ZMod p := x 0*y 1 - x 1*y 0

def pol (M N : Mat) (x y : V p) : ZMod p :=
  x 0 * (y 0 * coeff M N 0 0 + y 1 * coeff M N 0 1) +
  x 1 * (y 0 * coeff M N 0 1 + y 1 * coeff M N 1 1)

theorem covariant (M N : Mat) (x y u v : V p) :
    pol M N x y * wedge u v =
      bil M x u * bil N y v - bil M x v * bil N y u +
      bil M y u * bil N x v - bil M y v * bil N x u := by
  unfold pol coeff bil wedge
  push_cast
  ring

variable [Fact p.Prime]

theorem kernel {M N : Mat} {x y : V p}
    (h : wedge x y ≠ 0) (h₀ : pol M N x x = 0) (h₁ : pol M N x y = 0) :
    x 0 * coeff M N 0 0 + x 1 * coeff M N 0 1 = 0 ∧
    x 0 * coeff M N 0 1 + x 1 * coeff M N 1 1 = 0 := by
  unfold pol at h₀ h₁
  constructor
  · apply mul_left_cancel₀ h
    unfold wedge
    linear_combination y 1*h₀ - x 1*h₁
  apply mul_left_cancel₀ h
  unfold wedge
  linear_combination x 0*h₁ - y 0*h₀

theorem bad_prime {M N : Mat} {x y u v : V p}
    (h : wedge x y ≠ 0) (h' : wedge u v ≠ 0)
    (hM : bil M x u = 0) (hN : bil N x u = 0)
    (hT : bil M x v * bil N y u = bil M y u * bil N x v) :
    (p:ℤ) ∣ test M N ∧ pol M N x x = 0 ∧ pol M N x y = 0 := by
  have h₀ : pol M N x x = 0 := by
    apply mul_right_cancel₀ h'
    rw [covariant,hM,hN]
    ring
  have h₁ : pol M N x y = 0 := by
    apply mul_right_cancel₀ h'
    rw [covariant,hM,hN,hT]
    ring
  obtain ⟨ha,hb⟩ := kernel h h₀ h₁
  refine ⟨?_,h₀,h₁⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold test
  push_cast
  by_cases hx : x 0 = 0
  · have hx' : x 1 ≠ 0 := by intro hh; apply h; simp [wedge,hx,hh]
    apply mul_left_cancel₀ hx'
    linear_combination (coeff M N 0 0:ZMod p)*hb - (coeff M N 0 1:ZMod p)*ha
  apply mul_left_cancel₀ hx
  linear_combination (coeff M N 1 1:ZMod p)*ha - (coeff M N 0 1:ZMod p)*hb

theorem coefficient_bound {M N : Mat} {r : ℝ}
    (hM : ∀ i j, |(M i j:ℝ)| ≤ r) (hN : ∀ i j, |(N i j:ℝ)| ≤ r)
    (i j : Fin 2) : |(coeff M N i j:ℝ)| ≤ 4*r^2 := by
  have h (a b c d : Fin 2) : |(M a b : ℝ) * N c d| ≤ r^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hM a b) (hN c d) (abs_nonneg _) ((abs_nonneg _).trans (hM a b))
  unfold coeff
  push_cast
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (h i 0 j 1) (h i 1 j 0))) (h j 0 i 1)))
      (h j 1 i 0))
  linarith

theorem test_bound {M N : Mat} {r : ℝ}
    (hM : ∀ i j, |(M i j:ℝ)| ≤ r) (hN : ∀ i j, |(N i j:ℝ)| ≤ r) :
    |(test M N:ℝ)| ≤ 32*r^4 := by
  unfold test
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_pow]
  have h i j := coefficient_bound hM hN i j
  exact (add_le_add (mul_le_mul (h 0 0) (h 1 1) (abs_nonneg _) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) (h 0 1) 2)).trans_eq (by ring)

theorem certificate {M N : Mat} {x y u v : V p} (h₂ : (2:ZMod p) ≠ 0)
    {q : Flag p} (hq : Balanced q) (i : Fin 4) (hx : x = reduce (lift q i))
    (h : wedge x y ≠ 0) (h' : wedge u v ≠ 0)
    (hM : bil M x u = 0) (hN : bil N x u = 0)
    (hT : bil M x v * bil N y u = bil M y u * bil N x v)
    (hd : bil M y u * bil N y v ≠ bil M y v * bil N y u)
    {r : ℝ} (hb : ∀ i j, |(M i j:ℝ)| ≤ r) (hb' : ∀ i j, |(N i j:ℝ)| ≤ r)
    (hr : 8*r^2 < ((p:ℝ)^((49:ℝ)/100))^2) :
    (p:ℤ) ∣ test M N ∧ test M N ≠ 0 ∧ |(test M N:ℝ)| ≤ 32*r^4 := by
  obtain ⟨hp,h₀,h₁⟩ := bad_prime h h' hM hN hT
  obtain ⟨ha,hc⟩ := kernel h h₀ h₁
  have hy : pol M N y y ≠ 0 := by
    intro e
    have hh := covariant M N y y u v
    apply hd
    apply mul_left_cancel₀ h₂
    rw [e] at hh
    linear_combination -hh
  refine ⟨hp,?_,test_bound hb hb'⟩
  apply exclude_root (Fact.out : p.Prime) hq i
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx] at ha
    exact ha
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx] at hc
    exact hc
  · linarith [coefficient_bound hb hb' 0 0, coefficient_bound hb hb' 1 1]
  by_contra! h'
  obtain ⟨hA,hC⟩ := h'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hA hC hp
  unfold test at hp
  push_cast at hp
  rw [hA,zero_mul,zero_sub,neg_eq_zero,sq_eq_zero_iff] at hp
  exact hy (by simp [pol,hA,hC,hp])

end
end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.certificate
