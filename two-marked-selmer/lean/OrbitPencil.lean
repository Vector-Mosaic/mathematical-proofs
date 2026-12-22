import OrbitRoots
import WitnessQuartic

/-! The local strict condition rules out every marked branch over the
ground field. The residual pencil is monic, so infinity is excluded too. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap

theorem eval_rescale {K : Type} [Field K] (f : Q K) (u v t : K) :
    eval f (t*u) (t*v) = t^4 * eval f u v := by
  simp only [eval]
  ring

theorem right_chart {K : Type} [Field K] {f : Q K} (h : f.a ≠ 0)
    {v : Fin 2 → K} (hv : v ≠ 0) (he : eval f (v 0) (v 1) = 0) :
    ∃ m, eval f m 1 = 0 := by
  have hn : v 1 ≠ 0 := by
    intro hz
    have hn : v 0 ≠ 0 := by
      intro h0
      exact hv (funext fun i => by fin_cases i <;> assumption)
    simp [eval,hz,h,hn] at he
  refine ⟨(v 1)⁻¹ * v 0,?_⟩
  rw [← inv_mul_cancel₀ hn,eval_rescale,he,mul_zero]

theorem pencil_compare {K : Type} [Field K] (a b r s m : K) :
    eval (pencilForm a b r s) m 1 =
      Witness.quartic a b (r*s+r*(-r-s)+s*(-r-s)) r m := by
  rw [eval_pencilForm]
  unfold Witness.quartic
  ring

variable {p : ℕ} [Fact p.Prime] {x : Label}

theorem local_pencil (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    {i : Fin 4} (hi : i ≠ 0) :
    ¬ HasRoot (B0 (x.1 : ℚ_[p]) x.2.1 x.2.2.1 x.2.2.2) i := by
  rintro ⟨v,hv,h⟩
  rw [quarticOf_B0] at h
  obtain ⟨m,hm⟩ := right_chart (by fin_cases i <;> first | contradiction | exact one_ne_zero) hv h
  fin_cases i
  · contradiction
  · change eval (pencilForm _ _ _ _) m 1 = 0 at hm
    apply Witness.noQuartic_padic hp hx (Or.inl rfl) m
    rw [pencil_compare] at hm
    simpa [model,third] using hm
  · change eval (pencilForm _ _ _ _) m 1 = 0 at hm
    apply Witness.noQuartic_padic hp hx (Or.inr (Or.inl rfl)) m
    rw [pencil_compare] at hm
    simp [model,third,Witness.quartic] at hm ⊢
    linear_combination hm
  · change eval (pencilForm _ _ _ _) m 1 = 0 at hm
    apply Witness.noQuartic_padic hp hx (Or.inr (Or.inr rfl)) m
    rw [pencil_compare] at hm
    simp [model,third,Witness.quartic] at hm ⊢
    linear_combination hm

theorem exclude_pencils {B : Mat ℚ} (hp : 101 ≤ p)
    (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (hpB : ∃ g : G ℚ_[p], g • B0 (x.1 : ℚ_[p]) x.2.1 x.2.2.1 x.2.2.2 =
      (algebraMap ℚ ℚ_[p]).mapMatrix B)
    {i : Fin 4} (hi : i ≠ 0) : ¬ HasRoot B i := by
  intro h
  obtain ⟨g,hg⟩ := hpB
  have ht := h.map (algebraMap ℚ ℚ_[p])
  rw [← hg] at ht
  exact local_pencil hp hx hi ht.pull

end TwoMarked.Orbit
