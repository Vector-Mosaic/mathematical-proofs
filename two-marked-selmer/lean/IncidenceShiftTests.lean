import IncidenceShiftSelect
import TransferencePencilDefect

/-! # Exact pencils and accidental congruences -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section
namespace Shift

def genuine (q : Quad) : Prop :=
  Pencil.Defect q.1 q.2.1 q.2.2.1 q.2.2.2

def residue (q : Quad) : Fin 5 → ℤ :=
  let u := q.1
  let v := q.2.1
  let w := q.2.2.1
  let z := q.2.2.2
  let a := Pencil.inner u u
  let b := Pencil.inner u v
  let c := Pencil.inner u w
  let s := b*c-a*Pencil.inner v w
  let d := a*Pencil.inner u z-s
  ![a*Pencil.inner v v - b^2, a*Pencil.inner w w - c^2, a^2*Pencil.inner v z - b*d,
    a^2*Pencil.inner w z - c*d, a^3*Pencil.inner z z - d^2]

theorem detect {p : ℕ} [Fact p.Prime] {q : Quad} (h : reduced p q) :
    genuine q ∨ ∃ i, (p : ℤ) ∣ residue q i ∧ residue q i ≠ 0 := by
  dsimp only [reduced,relation] at h
  obtain ⟨hu,hs,hv,hw,hvz,hwz,hz⟩ := h
  by_cases ht : ∃ i, residue q i ≠ 0
  · obtain ⟨i,hi⟩ := ht
    refine .inr ⟨i,?_,hi⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i <;> simp [residue,hv,hw,hvz,hwz,hz]
  push Not at ht
  left
  dsimp only [genuine,Pencil.Defect]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro he; apply hu; rw [he,Int.cast_zero]
  · intro he; apply hs; rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_sub,he,Int.cast_zero]
  · simpa [residue,sub_eq_zero] using ht 0
  · simpa [residue,sub_eq_zero] using ht 1
  · simpa [residue,sub_eq_zero] using ht 2
  · simpa [residue,sub_eq_zero] using ht 3
  · simpa [residue,sub_eq_zero] using ht 4

theorem metric_size {r : ℝ} {u v : Pencil.Block} (hu : Pencil.Bounded (4*r) u)
    (hv : Pencil.Bounded (4*r) v) : |(Pencil.inner u v : ℝ)| ≤ 64*r^2 := by
  have h : 0 ≤ 4*r := (abs_nonneg _).trans (hu 0 0)
  have h' i j k l : |(u i j:ℝ)*v k l| ≤ 4*r*(4*r) := by
    rw [abs_mul]
    exact mul_le_mul (hu i j) (hv k l) (by positivity) h
  unfold Pencil.inner
  push_cast
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h' _ _ _ _) (h' _ _ _ _)))
      (h' _ _ _ _))) (h' _ _ _ _)).trans_eq (by ring))


private theorem diff_bound {A B x y : ℝ} (h : |x| ≤ A) (h' : |y| ≤ B) :
    |x-y| ≤ A + B := (abs_sub _ _).trans (add_le_add h h')

private theorem prod_bound {A B x y : ℝ} (h : |x| ≤ A) (h' : |y| ≤ B) :
    |x*y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul h h' (by positivity) ((abs_nonneg _).trans h)

private theorem pow_bound {A x : ℝ} (h : |x| ≤ A) (n : ℕ) :
    |x^n| ≤ A ^ n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem residue_size {B : Tensor} {r : ℝ} (hr : 1 ≤ r) (hb : ∀ u, |(B u:ℝ)| ≤ r)
    (s : Step) (i : Fin 5) : |(residue (blocks s B) i:ℝ)| ≤ 167772160*r^8 := by
  obtain ⟨hu,hv,hw,hz⟩ := blocks_bound s hb
  have ha := metric_size hu hu
  have h₁ := metric_size hu hv
  have h₂ := metric_size hu hw
  have hs := diff_bound (prod_bound h₁ h₂) (prod_bound ha (metric_size hv hw))
  have hd := diff_bound (prod_bound ha (metric_size hu hz)) hs
  let H := 64*r^2
  have hH : 1 ≤ H := by unfold H; nlinarith
  have he : 167772160*r^8 = 10*H^4 := by unfold H; ring
  have hq : H*H + H^2 ≤ 10*H^4 := by
    have h' := pow_le_pow_right₀ hH (by decide : 2 ≤ 4)
    nlinarith [sq_nonneg H]
  have hc : H^2*H + H*(H*H + (H*H + H*H)) ≤ 10*H^4 := by
    have h' := pow_le_pow_right₀ hH (by decide : 3 ≤ 4)
    nlinarith [show 0 ≤ H^3 by positivity]
  rw [he]
  fin_cases i <;> simp [residue]
  · exact (diff_bound (prod_bound ha (metric_size hv hv)) (pow_bound h₁ 2)).trans hq
  · exact (diff_bound (prod_bound ha (metric_size hw hw)) (pow_bound h₂ 2)).trans hq
  · exact (diff_bound (prod_bound (pow_bound ha 2) (metric_size hv hz))
      (prod_bound h₁ hd)).trans hc
  · exact (diff_bound (prod_bound (pow_bound ha 2) (metric_size hw hz))
      (prod_bound h₂ hd)).trans hc
  exact (diff_bound (prod_bound (pow_bound ha 3) (metric_size hz hz))
    (pow_bound hd 2)).trans_eq (by unfold H; ring)

end Shift
end
end TwoMarked.Incidence.Chart
