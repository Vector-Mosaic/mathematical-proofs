import UpperCount

/-! # A small cubic in the repeated-abscissa case

With the repeated root r and d = ar + b, use u = -4d/(z-r).
The inverse is z = r - 4d/u. The monic integral polynomial in u has
coefficient sizes H, H², H³ and discriminant of size at most a constant
times H⁶, uniformly even if d is small. -/

noncomputable section
open scoped Classical
open Finset IntermediateField
namespace TwoMarked.UpperBound

def smallCubic (a b r : ℤ) : Cubic ℤ :=
  ⟨1,-8*a,16*(12*r+a^2),-256*(a*r+b)⟩

/-- An integral monic polynomial yielding the same simple extension for every
root of the original cubic over the algebraic closure of the rationals. -/
def Presents (x : Label) (P : Cubic ℤ) : Prop :=
  P.a = 1 ∧ ∀ z : AlgebraicClosure ℚ, cubic x z = 0 →
    ∃ u : AlgebraicClosure ℚ, Polynomial.aeval u P.toPoly = 0 ∧ ℚ⟮z⟯ = ℚ⟮u⟯

lemma repeated_cubic {K : Type} [Field K] [CharZero K]
    (a b r : ℤ) (j : Fin 3) (z : K) :
    cubic (repeatLabel a b r j) z = (z-r)^2*(z+2*r)+(a*z+b)^2/4 := by
  fin_cases j <;> norm_num [repeatLabel,cubic,third] <;> ring

theorem repeated_presentation (a b r : ℤ) (j : Fin 3)
    (hn : ¬ Reducible (repeatLabel a b r j)) :
    Presents (repeatLabel a b r j) (smallCubic a b r) := by
  refine ⟨rfl, fun z hz => ?_⟩
  rw [repeated_cubic] at hz
  have h₀ : a*r+b ≠ 0 := by
    intro e
    refine hn ⟨(r : ℚ), ?_⟩
    rw [repeated_cubic, show (a : ℚ)*r+b = 0 by exact_mod_cast e]
    ring
  let d : AlgebraicClosure ℚ := ↑(a*r+b)
  have hd : d ≠ 0 := Int.cast_ne_zero.mpr h₀
  have ht : z-r ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hz
    have he : d^2 = 0 := by
      unfold d
      push_cast
      linear_combination 4 * hz
    exact hd (sq_eq_zero_iff.mp he)
  let u := -4*d/(z-r)
  refine ⟨u, ?_, ?_⟩
  · simp only [smallCubic, Cubic.toPoly, map_add, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [eq_intCast]
    unfold u d
    push_cast
    field_simp
    linear_combination (-256*((a : AlgebraicClosure ℚ)*r+b)) * hz
  · have hinv : z = r - 4*d/u := by
      unfold u
      field_simp
      ring
    have dm (S : IntermediateField ℚ (AlgebraicClosure ℚ)) : d ∈ S := intCast_mem _ _
    have fm (S : IntermediateField ℚ (AlgebraicClosure ℚ)) :
        (4 : AlgebraicClosure ℚ) ∈ S := by simp
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      nth_rw 1 [hinv]
      exact sub_mem (intCast_mem _ _) (div_mem (mul_mem (fm _) (dm _))
        (mem_adjoin_simple_self ℚ u))
    · rw [adjoin_simple_le_iff]
      exact div_mem (mul_mem (neg_mem (fm _)) (dm _))
        (sub_mem (mem_adjoin_simple_self ℚ z) (intCast_mem _ _))

def cubicConstant : ℕ :=
  8^2*208^2 + 4*208^3 + 4*8^3*512 + 27*512^2 + 18*8*208*512

lemma small_discr {a b r : ℤ} {H : ℕ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H^3) (hr : r.natAbs ≤ H^2) :
    (smallCubic a b r).discr.natAbs ≤ cubicConstant * H^6 := by
  let P := smallCubic a b r
  have hB : P.b.natAbs ≤ 8*H := by
    change (-8*a).natAbs ≤ _
    rw [Int.natAbs_mul, show (-8 : ℤ).natAbs = 8 from rfl]
    gcongr
  have hC : P.c.natAbs ≤ 208*H^2 := by
    change (16*(12*r+a^2)).natAbs ≤ _
    rw [Int.natAbs_mul, show (16 : ℤ).natAbs = 16 from rfl]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..)).trans
    rw [Int.natAbs_mul, Int.natAbs_pow, show (12 : ℤ).natAbs = 12 from rfl]
    calc
      _ ≤ 16*(12*H^2+H^2) := by gcongr
      _ = _ := by ring
  have hD : P.d.natAbs ≤ 512*H^3 := by
    change (-256*(a*r+b)).natAbs ≤ _
    rw [Int.natAbs_mul, show (-256 : ℤ).natAbs = 256 from rfl]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..)).trans
    rw [Int.natAbs_mul]
    calc
      _ ≤ 256*(H*H^2+H^3) := by gcongr
      _ = _ := by ring
  change P.discr.natAbs ≤ _
  unfold Cubic.discr
  refine (Int.natAbs_add_le ..).trans (Nat.add_le_add_right (Int.natAbs_sub_le ..) _ |>.trans ?_)
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _) _).trans ?_
  simp only [show P.a = 1 from rfl, one_pow, mul_one, Int.natAbs_pow, Int.natAbs_mul,
    show (4 : ℤ).natAbs = 4 from rfl, show (27 : ℤ).natAbs = 27 from rfl,
    show (18 : ℤ).natAbs = 18 from rfl]
  calc
    _ ≤ (8*H)^2 * (208*H^2)^2 + 4*(208*H^2)^3 + 4*(8*H)^3*(512*H^3)
      + 27*(512*H^3)^2 + 18*(8*H)*(208*H^2)*(512*H^3) := by gcongr
    _ = _ := by unfold cubicConstant; ring

theorem repeated_small_cubic {H : ℕ} {x : Label} (hx : x ∈ Frequency.raw H)
    (hr : Repeated x) (hn : ¬ Reducible x) :
    ∃ P : Cubic ℤ, Presents x P ∧ P.discr.natAbs ≤ cubicConstant * H^6 := by
  obtain ⟨r,her,j,hj⟩ := repeated_label hr
  obtain ⟨ha,hb,h₁,h₂,_⟩ := Frequency.mem_raw.mp hx
  refine ⟨smallCubic x.1 x.2.1 r, ?_, small_discr ha hb ?_⟩
  · nth_rw 1 [hj]
    exact repeated_presentation _ _ _ _ (hj ▸ hn)
  · exact her.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂)

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.repeated_small_cubic
