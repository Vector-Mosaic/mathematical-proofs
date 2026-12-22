import PackingMarks

/-! # Uniform multiplicity of the short equation

A fibre over fixed integer coefficients injects into the square of a set
of small integral points on a single short equation. No lower bound on
the spacing of the two abscissas is needed. -/

noncomputable section
namespace TwoMarked.Packing
open Finset Division ClassBound

lemma pos_root {x : Label} {N : ℕ} (hx : x ∈ below Set.univ N) :
    1 ≤ Nat.nthRoot 12 N := by
  by_contra! h
  have hn := Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N
  rw [show Nat.nthRoot 12 N = 0 by omega, zero_add, one_pow] at hn
  have hx₀ : x ∈ family 0 := by
    rw [show N = 0 by omega] at hx
    exact mem_height.mpr ⟨(mem_below.mp hx).2.1.trans (Nat.zero_le _), (mem_below.mp hx).2.2⟩
  have hd := Int.natAbs_pos.mpr (mem_height.mp hx₀).2
  simpa using hd.trans_le (delta_upper hx₀)

lemma below_size {x : Label} {N : ℕ} (hx : x ∈ below Set.univ N) :
    x ∈ family (2 * Nat.nthRoot 12 N) := by
  obtain ⟨_,hh,hd⟩ := mem_below.mp hx
  have h₁ := pos_root hx
  apply mem_height.mpr
  exact ⟨hh.trans ((Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N).le.trans
    (Nat.pow_le_pow_left (by omega) 12)), hd⟩

lemma lifted_size {z : ℤ} {r m k : ℕ} (h : z.natAbs ≤ (r * (2*m))^k)
    (hr : r ≤ 20) : |(z:ℝ)| ≤ (40*(m:ℝ))^k := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h.trans (Nat.pow_le_pow_left (show r*(2*m) ≤ 40*m by
    calc
      _ ≤ 20*(2*m) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring) k)

def labels (N : ℕ) (x : Label) : Finset Label :=
  (below Set.univ N).filter fun y => coeff y = coeff x

def marks (N : ℕ) (x : Label) : Finset (ℤ × ℤ) :=
  (labels N x).image first ∪ (labels N x).image second

theorem count_labels (N : ℕ) (x : Label) : (labels N x).card ≤ (marks N x).card^2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun y => (first y, second y))
  · intro y hy
    exact mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ hy),
      mem_union_right _ (mem_image_of_mem _ hy)⟩
  · intro y hy z hz h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact recover (mem_below.mp (mem_filter.mp hy).1).2.2
      ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) h₁ h₂

theorem in_marks {N : ℕ} {x : Label} {z : ℤ × ℤ} (hz : z ∈ marks N x) :
    z.2^2 = z.1^3+(coeff x).1*z.1+(coeff x).2 ∧
    |(z.1:ℝ)| ≤ (40*(Nat.nthRoot 12 N:ℝ))^2 ∧ |(z.2:ℝ)| ≤ (40*(Nat.nthRoot 12 N:ℝ))^3 := by
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h,hc⟩ := mem_filter.mp hy
    have hf := below_size h
    obtain ⟨h₁,h₂⟩ := point_size hf _ (mem_family.mp hf).2.2.1
    rw [← hc]
    exact ⟨first_eq y, lifted_size h₁ (by decide), lifted_size h₂ (by decide)⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h,hc⟩ := mem_filter.mp hy
    have hf := below_size h
    obtain ⟨h₁,h₂⟩ := point_size hf _ (mem_family.mp hf).2.2.2.1
    rw [← hc]
    exact ⟨second_eq y, lifted_size h₁ (by decide), lifted_size h₂ (by decide)⟩

/-- Squaring the point estimate incurs the class-number exponent 0.803. -/
theorem fibre_power (hp : PointsBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (x : Label), x ∈ below Set.univ N →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      (∃ z : K, z ^ 3 + (coeff x).1 * z + (coeff x).2 = 0 ∧
        Algebra.adjoin ℚ ({z}:Set K) = ⊤) →
      ((labels N x).card : ℝ) ≤ C * (Nat.nthRoot 12 N : ℝ)^ε * (h₂ K:ℝ)^(0.803 : ℝ) := by
  obtain ⟨C,hC,hp'⟩ := hp (half_pos hε)
  refine ⟨max 1 (C^2 * 40^ε), le_max_left _ _, ?_⟩
  intro N x hx K _ _ hd hz
  have hH : (1:ℝ) ≤ Nat.nthRoot 12 N := by exact_mod_cast pos_root hx
  obtain ⟨ha,hb⟩ := coeff_size (below_size hx)
  have hpt := hp' K hd (40*Nat.nthRoot 12 N) (coeff x).1 (coeff x).2 (by linarith)
    (lifted_size ha le_rfl) (lifted_size hb le_rfl) hz (marks N x) (fun _ h => in_marks h)
  calc
    _ ≤ ((marks N x).card : ℝ)^2 := by exact_mod_cast count_labels N x
    _ ≤ (C * (40*(Nat.nthRoot 12 N:ℝ))^(ε/2) * (h₂ K:ℝ)^(0.4015:ℝ))^2 :=
      pow_le_pow_left₀ (by positivity) hpt 2
    _ = (C^2 * 40^ε) * (Nat.nthRoot 12 N:ℝ)^ε * (h₂ K:ℝ)^(0.803 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast (by positivity),
        show ε/2 * ((2:ℕ):ℝ) = ε by norm_num,
        show 0.4015 * ((2:ℕ):ℝ) = (0.803:ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem fibre_bound (hp : PointsBound) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (x : Label), x ∈ below Set.univ N →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      (∃ z : K, z ^ 3 + (coeff x).1 * z + (coeff x).2 = 0 ∧
        Algebra.adjoin ℚ ({z}:Set K) = ⊤) →
      (((below Set.univ N).filter fun y => coeff y = coeff x).card : ℝ) ≤
        C * (Nat.nthRoot 12 N : ℝ)^(1/100:ℝ) * (h₂ K:ℝ) := by
  obtain ⟨C,hC,h⟩ := fibre_power hp (show (0:ℝ) < 1/100 by norm_num)
  refine ⟨C,hC,?_⟩
  intro N x hx K _ _ hd hz
  have hpK : (1:ℝ) ≤ h₂ K := by
    exact_mod_cast (show 1 ≤ h₂ K from Nat.card_pos)
  exact (h N x hx K hd hz).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hpK (show (0.803:ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)) (by have : 0 ≤ C := zero_le_one.trans hC; positivity))

#print axioms fibre_bound

end TwoMarked.Packing
