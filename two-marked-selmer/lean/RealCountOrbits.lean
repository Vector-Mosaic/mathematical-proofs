import RealCountTensor

/-! # Shape counts on finite families of distinct integral orbits -/
open Finset
noncomputable section
namespace TwoMarked.RealCount
open Orbit

variable {X : Type} {S : Finset X} {j : X → Shape} {B : X → Mat ℤ} {C : ℝ}

structure ReducedFamily (S : Finset X) (j : X → Shape) (B : X → Mat ℤ) (C : ℝ) : Prop where
  positive : 1 ≤ C
  regular : ∀ x ∈ S, Regular (B x)
  separate : ∀ x ∈ S, ∀ y ∈ S, ∀ g : G' ℤ, g • B x = B y → x = y
  bound : ∀ x ∈ S, ∀ s, |(↑(coef (B x) s) : ℝ)| ≤ width C (j x) s

lemma ReducedFamily.entry {x : X} (F : ReducedFamily S j B C)
    (hx : x ∈ S) {s : Index} (h : coef (B x) s ≠ 0) : 1 ≤ width C (j x) s :=
  le_trans (by exact_mod_cast Int.one_le_abs h) (F.bound x hx s)

lemma width_scale {C : ℝ} (hc : 0 < C) (j : Shape) (s : Index) :
    width C j s ≤ width (16*C) j s := by
  have h : width (16*C) j s = 16 * width C j s := by unfold width; ring
  rw [h]
  linarith [width_pos hc j s]

lemma count_by_shapes (S : Finset X) (j : X → Shape) :
    (S.card : ℝ) = ∑ k ∈ S.image j, ((S.filter (fun x => j x = k)).card : ℝ) := by
  simpa using (sum_fiberwise_of_maps_to (s := S) (t := S.image j)
    (g := j) (fun x hx => mem_image_of_mem j hx) (fun _ => (1 : ℝ))).symm

lemma ReducedFamily.main_width (F : ReducedFamily S j B C)
    (hmain : ∀ x ∈ S, coef (B x) ∅ ≠ 0) (k : Shape) (hk : k ∈ S.image j) :
    (D k : ℝ) ≤ 16*C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  have h := (F.entry hx (hmain x hx)).trans
    (width_scale (zero_lt_one.trans_le F.positive) _ _)
  rwa [width_empty,le_div_iff₀ (D_pos _), one_mul] at h

lemma ReducedFamily.lift_mem (F : ReducedFamily S j B C) (k : Shape) :
    ∀ x ∈ S.filter (fun x => j x = k), ∀ n ∈ shears k, ∀ s,
      |(shearImage B (x,n) s : ℝ)| ≤ width (16*C) k s := by
  intro x hx n hn s
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  exact shear_width (zero_lt_one.trans_le F.positive) hn (F.bound x hx') s

lemma ReducedFamily.lift_inj (F : ReducedFamily S j B C) (k : Shape) :
    Set.InjOn (shearImage B) ↑((S.filter (fun x => j x = k)) ×ˢ shears k) :=
  shear_image_inj B _ k (fun x hx => F.regular x (mem_filter.mp hx).1)
    (fun x hx y hy => F.separate x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)

theorem ReducedFamily.main_upper {m : ℕ} [NeZero m] (F : ReducedFamily S j B C)
    (hmain : ∀ x ∈ S, coef (B x) ∅ ≠ 0) (A : Finset (Index → ZMod m))
    (ha : ∀ x ∈ S, ∀ g : G' ℤ, (fun s => (↑(coef (g • B x) s) : ZMod m)) ∈ A) :
    (S.card : ℝ) ≤
      ((A.card : ℝ) / (m : ℝ)^16 + m / (16*C)) * (3^16 * (16*C)^16) * 16 := by
  rw [count_by_shapes S j]
  have hc := zero_lt_one.trans_le F.positive
  exact main_moving_upper (C := 16*C) (by positivity) (S.image j)
    (fun k => S.filter (fun x => j x = k)) A (fun _ => shearImage B) (F.main_width hmain)
    (fun k _ => F.lift_mem k)
    (fun _ _ x hx n _ => ha x (mem_filter.mp hx).1 (shift (param n)))
    (fun k _ => F.lift_inj k)

theorem ReducedFamily.main_tail {L : ℝ} (F : ReducedFamily S j B C)
    (hmain : ∀ x ∈ S, coef (B x) ∅ ≠ 0)
    (hL : 0 < L) (hD : ∀ x ∈ S, L ≤ D (j x)) :
    (S.card : ℝ) ≤ 3^16 * (16*C)^16 / L * 16 := by
  rw [count_by_shapes S j]
  have hc := zero_lt_one.trans_le F.positive
  apply tail_bound _ _ hL (by positivity)
  · rintro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact hD x hx
  · intros; positivity
  · intro k hk
    have hU (s : Index) (_ : s ∉ (∅ : Finset Index)) : 1 ≤ width (16*C) k s := by
      apply le_trans _ (width_mono (by positivity) k (empty_subset s))
      rw [width_empty, le_div_iff₀ (D_pos k), one_mul]
      exact F.main_width hmain k hk
    simpa using zero_box_bound (C := 16*C) (by positivity) k _ ∅ (shearImage B)
      hU (F.lift_mem k) (by simp) (F.lift_inj k)

end TwoMarked.RealCount
