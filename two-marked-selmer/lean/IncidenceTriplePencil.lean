import IncidenceReciprocal
import IncidenceParam

/-!
# The pencil through three pairwise opposite singular flags

Each projection identifies the pencil with the projective line. We check
singularity by testing both independent directions in each slot, including
in characteristic two. This lets us prescribe the first lines of two
opposite singular flags without adding parameters to the sieve.
-/

namespace TwoMarked.Incidence.Chart.Triple

open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b c d : Pt p}

private theorem inject (R : Ratio a b c) (S : Ratio a b d) (he : R.s = S.s) : c = d := by
  apply (det_eq_zero c d).mp
  unfold det
  rw [R.step, R.step, S.step, S.step, he]
  ring

private theorem realize (hab : a ≠ b) (s : ZMod p) :
    ∃ c, ∃ hac : a ≠ c, (ratio hab hac).s = s := by
  let f : { c : Pt p // a ≠ c } → ZMod p := fun c => (ratio hab c.property).s
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fun c d h => Subtype.ext (inject (ratio hab c.property) (ratio hab d.property) h), ?_⟩
    rw [Fintype.card_subtype_compl (fun c => a = c)]
    simp [Pt]
  obtain ⟨⟨c, hc⟩, he⟩ := hf.2 s
  exact ⟨c, hc, he⟩

private def flip (R : Ratio a b c) (hs : R.s ≠ 0) (hac : a ≠ c) : Ratio b a c where
  s := R.s⁻¹
  u := R.u * R.s
  unit := mul_ne_zero R.unit hs
  vanishes := iff_of_false (inv_ne_zero hs) hac
  step := by
    intro i
    rw [R.step]
    field_simp
    ring

variable {B : Tensor} {x y z w : Flag p}

private theorem zero_along (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (R : ∀ i, Ratio (x i) (y i) (z i)) (W : ∀ i, Ratio (x i) (y i) (w i))
    (t : ZMod p) (hs : ∀ i, (W i).s = t * (R i).s) (i : Fin 4) :
    value B (update w i (x i)) = 0 := by
  have he : mix w (mix x y {i}) (univ.erase i) = update w i (x i) := by
    funext j
    by_cases e : j = i
    · subst j
      simp [mix]
    simp [mix, e]
  have ht := one hx hy W (notMem_erase i univ)
  unfold term at ht
  rw [he] at ht
  simp_rw [hs, mul_assoc, ← Finset.mul_sum, reciprocal hx hy hz R i, mul_zero] at ht
  exact ht

private def InPencil (hxy : ∀ i, x i ≠ y i) (R : ∀ i, Ratio (x i) (y i) (z i))
    (w : Flag p) : Prop :=
  w = x ∨ ∃ (hxw : ∀ i, x i ≠ w i) (t : ZMod p),
    ∀ i, (ratio (hxy i) (hxw i)).s = t * (R i).s

private theorem complete (hxy : ∀ i, x i ≠ y i) (R : ∀ i, Ratio (x i) (y i) (z i))
    (hr : ∀ i, (R i).s ≠ 0) (a : Pt p) :
    ∃ w : Flag p, InPencil hxy R w ∧ w 0 = a := by
  by_cases ha : x 0 = a
  · exact ⟨x, Or.inl rfl, ha⟩
  let t := (ratio (hxy 0) ha).s / (R 0).s
  choose w hw hs using fun i => realize (hxy i) (t * (R i).s)
  refine ⟨w, Or.inr ⟨hw, t, hs⟩, inject (ratio (hxy 0) (hw 0)) (ratio (hxy 0) ha) ?_⟩
  exact (hs 0).trans (div_mul_cancel₀ _ (hr 0))

private theorem opposite_of_first {v : Flag p} (hxy : ∀ i, x i ≠ y i)
    (R : ∀ i, Ratio (x i) (y i) (z i)) (hr : ∀ i, (R i).s ≠ 0)
    (hw : InPencil hxy R w) (hv : InPencil hxy R v) (hne : w 0 ≠ v 0) :
    ∀ i, w i ≠ v i := by
  rcases hw with rfl | ⟨hxw, t, hs⟩ <;> rcases hv with rfl | ⟨hxv, t', hs'⟩
  · exact (hne rfl).elim
  · exact hxv
  · exact fun i => (hxw i).symm
  intro i he
  have hh : (ratio (hxy i) (hxw i)).s = (ratio (hxy i) (hxv i)).s := by
    simp only [ratio, he]
  have ht := mul_right_cancel₀ (hr i) (((hs i).symm.trans hh).trans (hs' i))
  apply hne
  apply inject (ratio (hxy 0) (hxw 0)) (ratio (hxy 0) (hxv 0))
  rw [hs, hs', ht]

private theorem singular (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (hxy : ∀ i, x i ≠ y i) (hxz : ∀ i, x i ≠ z i)
    (R : ∀ i, Ratio (x i) (y i) (z i)) (hr : ∀ i, (R i).s ≠ 0)
    (hw : InPencil hxy R w) : B ∈ A w := by
  rcases hw with rfl | ⟨hxw, t, hs⟩
  · exact hx
  let W := fun i => ratio (hxy i) (hxw i)
  by_cases ht : t = 0
  · have he : y = w := funext fun i =>
      (W i).vanishes.mp ((hs i).trans (by rw [ht, zero_mul]))
    exact he ▸ hy
  have hW (i) : (W i).s ≠ 0 := (hs i).symm ▸ mul_ne_zero ht (hr i)
  have h1 := zero_along hx hy hz R W t hs
  have h2 := zero_along hy hx hz (fun i => flip (R i) (hr i) (hxz i))
    (fun i => flip (W i) (hW i) (hxw i)) t⁻¹ (by
      intro i
      change (ratio (hxy i) (hxw i)).s⁻¹ = t⁻¹ * (R i).s⁻¹
      rw [hs, mul_inv])
  have hh (i : Fin 4) := chart_two B w i (x i) (y i) (hxy i)
    ((value_zero _ _).mp (h1 i)) ((value_zero _ _).mp (h2 i))
  exact (singular_iff _ _).mpr (mem_filter.mpr ⟨mem_univ _,
    by simpa using hh 0 (w 0), hh⟩)

theorem rebase (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (hxy : ∀ i, x i ≠ y i) (hxz : ∀ i, x i ≠ z i) (hyz : ∀ i, y i ≠ z i) :
    ∃ v w : Flag p, v 0 = point 0 ∧ w 0 = point 1 ∧
      B ∈ A v ∧ B ∈ A w ∧ ∀ i, v i ≠ w i := by
  let R := fun i => ratio (hxy i) (hxz i)
  have hr (i) : (R i).s ≠ 0 := mt (R i).vanishes.mp (hyz i)
  obtain ⟨v, hv, h0⟩ := complete hxy R hr (point 0)
  obtain ⟨w, hw, h1⟩ := complete hxy R hr (point 1)
  exact ⟨v, w, h0, h1, singular hx hy hz hxy hxz R hr hv, singular hx hy hz hxy hxz R hr hw,
    opposite_of_first hxy R hr hv hw (by rw [h0, h1]; simp [point])⟩

end
end TwoMarked.Incidence.Chart.Triple
