import GlueWindow

/-! # Finite masks on the orbit sets -/

noncomputable section
open TwoMarked.Orbit TwoMarked.Comparison
open scoped Classical
namespace TwoMarked.Glue

variable (R : Finset IntegralOrbit) (C : Finset RationalOrbit) (ex : IntegralOrbit → ℕ → Prop)

/-- Outside the classification and two explicit local assertions, all
finite mask obligations follow from the integral orbit product. -/
theorem window_sound (P : ℕ) (x : Label)
    (hall : Complete R C) (hl : ∀ c ∈ C, LocallyIntegral c)
    (hr : ∀ c ∈ C, Regular c) (hf : ∀ c ∈ C, Free c)
    (hsol : ∀ o ∈ R, (∀ p, Nat.Prime p → P < p → ¬ex o p) → forget o ∈ C)
    (hnod : ∀ o ∈ R, ∀ p ∈ orbitSupport o, P < p → ¬ex o p →
      orbitMult o p = 1 + (model x).Δ.natAbs.factorization p / 2) :
    (window R C ex).Sound P x where
  supported := fun o _ p hp => window_supported R C ex o p hp
  matched := fun o _ c h => ((window_owner R C ex o c).mp h).1
  represented := window_represented R C ex hall hl
  glue := window_glue R C ex hall hr hf
  soluble o ho h := ⟨forget o, (window_owner R C ex _ _).mpr
    ⟨hsol o ho (fun p hp hP he => h ⟨p,hp,hP,he⟩),rfl⟩⟩
  nodal := hnod

theorem mult_outside {o : IntegralOrbit} (hr : Regular (forget o)) {n : ℕ}
    (hn : n ∉ orbitSupport o) : orbitMult o n = 1 := by
  have hd := (regular_int (forget_out _)).mp hr
  have hle : mult (rationalize o.out) n ≤ 1 :=
    le_of_not_gt fun h => hn ((mem_support hd _).mpr h)
  exact le_antisymm hle (mult_pos hd _)

theorem window_before (P : ℕ) {o : IntegralOrbit} (hr : Regular (forget o)) :
    (window R C ex).before P o =
      ∏ p ∈ (P+1).primesBelow, orbitMult o p := by
  change ∏ p ∈ (orbitSupport o).filter (· ≤ P), orbitMult o p = _
  apply Finset.prod_subset
  · intro p hp
    obtain ⟨hs,hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hle, (supported hs).1⟩
  · intro p hp hs
    exact mult_outside hr fun h =>
      hs (Finset.mem_filter.mpr ⟨h,Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1⟩)

theorem window_truncated (P : ℕ) {o : IntegralOrbit} (hr : Regular (forget o)) :
    (window R C ex).truncated P o =
      ∏ p ∈ (P+1).primesBelow, (orbitMult o p : ℝ)⁻¹ := by
  rw [Window.truncated, window_before R C ex P hr,Nat.cast_prod,Finset.prod_inv_distrib]

/-- The exact literal local weight, independent of integrality choices that
are already enforced by the finite mask. -/
def localWeight (A : Mat ℤ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    (Nat.card ↥(choices ((Int.castRingHom ℚ_[p]).mapMatrix A)) : ℝ)⁻¹
  else 1

theorem localWeight_eq (A : Mat ℤ) (p : ℕ) :
    localWeight A p = (orbitMult (integralOrbit A) p : ℝ)⁻¹ := by
  rw [orbitMult_mk, localWeight, mult]
  split
  · rename_i hp
    let : Fact p.Prime := ⟨hp⟩
    exact congrArg (fun B : Mat ℚ_[p] => (Nat.card ↥(choices B) : ℝ)⁻¹)
      (int_atPlace A ⟨p,hp⟩).symm
  · simp

theorem window_truncated_mk (P : ℕ) {A : Mat ℤ} (hn : D A ≠ 0) :
    (window R C ex).truncated P (integralOrbit A) =
      ∏ p ∈ (P+1).primesBelow, localWeight A p := by
  have hr : Regular (forget (integralOrbit A)) := (regular_int rfl).mpr hn
  rw [window_truncated R C ex P hr]
  exact Finset.prod_congr rfl fun p _ => (localWeight_eq _ _).symm

end TwoMarked.Glue

#print axioms TwoMarked.Glue.window_sound
#print axioms TwoMarked.Glue.window_truncated_mk
