import RealCount

/-! # A bounded substitute for an averaged fundamental multiset

A point in a bounded test set carries the reciprocal number of group elements
sending it into that set.  This is a partition of unity over each represented
orbit, counting transformations.  The count over distinct points divides by
the stabilizer order. Local finiteness and negligible boundaries suffice for
the fixed-residue limit.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace TwoMarked.RealCount

variable (Γ : Type) {X : Type} [Group Γ] [MulAction Γ X]

def hits (A : Set X) (x : X) : Set Γ := {g | g • x ∈ A}

def weight (A : Set X) (x : X) : ℝ :=
  if x ∈ A then ((hits Γ A x).ncard : ℝ)⁻¹ else 0

theorem weight_nonneg (A : Set X) (x : X) : 0 ≤ weight Γ A x := by
  unfold weight
  split <;> positivity

theorem weight_le (A : Set X) (x : X) : ‖weight Γ A x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg Γ _ _)]
  unfold weight
  split
  · by_cases h : (hits Γ A x).ncard = 0
    · simp [h]
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  · norm_num

theorem ncard_hits_smul (A : Set X) (x : X) (g : Γ) :
    (hits Γ A (g • x)).ncard = (hits Γ A x).ncard := by
  apply Set.ncard_congr (fun h _ => h*g)
  · intro h hh
    change (h*g) • x ∈ A
    rwa [mul_smul]
  · exact fun _ _ _ _ he => mul_right_cancel he
  · intro h hh
    exact ⟨h*g⁻¹, by simpa [hits, ← mul_smul] using hh, inv_mul_cancel_right h g⟩

theorem weight_smul (A : Set X) (x : X) (g : Γ) :
    weight Γ A (g • x) =
    if g ∈ hits Γ A x then ((hits Γ A x).ncard : ℝ)⁻¹ else 0 := by
  rw [weight, ncard_hits_smul]
  by_cases h : g ∈ hits Γ A x
  · rw [ite_eq_left h, ite_eq_left (show g • x ∈ A from h)]
  · rw [ite_eq_right h, ite_eq_right (show g • x ∉ A from h)]

theorem sum_weight (A : Set X) (x : X) (ht : (hits Γ A x).Finite) :
    ∑' g : Γ, weight Γ A (g • x) = if (hits Γ A x).Nonempty then 1 else 0 := by
  rw [tsum_eq_sum (s := ht.toFinset) (fun g hg => by
    rw [weight_smul, ite_eq_right (mt ht.mem_toFinset.mpr hg)])]
  rw [sum_congr rfl (g := fun _ => ((hits Γ A x).ncard : ℝ)⁻¹)
    (fun g hg => by rw [weight_smul, ite_eq_left (ht.mem_toFinset.mp hg)])]
  rw [sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ ht]
  split_ifs with h
  · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ((Set.ncard_pos ht).mpr h).ne')
  · have hz : (hits Γ A x).ncard = 0 := Nat.eq_zero_of_not_pos (mt (Set.ncard_pos ht).mp h)
    simp [hz]

theorem weight_at_covered (A : Set X) (x : X) (ht : (hits Γ A x).Finite)
    (hx : x ∈ A) : ∑' g : Γ, weight Γ A (g • x) = 1 := by
  rw [sum_weight Γ A x ht, ite_eq_left]
  exact ⟨1, by simpa only [hits, Set.mem_ofPred, one_smul]⟩

theorem sum_weight_ennreal (A : Set X) (x : X) (ht : (hits Γ A x).Finite) :
    ∑' g : Γ, ENNReal.ofReal (weight Γ A (g • x)) =
    if (hits Γ A x).Nonempty then 1 else 0 := by
  have hs : Summable (fun g : Γ => weight Γ A (g • x)) := by
    apply summable_of_ne_finset_zero (s := ht.toFinset)
    intro g hg
    rw [weight_smul, ite_eq_right (mt ht.mem_toFinset.mpr hg)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => weight_nonneg Γ _ _) hs, sum_weight Γ _ _ ht]
  split <;> simp

/-- Conversion between the group count and the count of distinct orbit points. -/
theorem ncard_hits (A : Set X) (x : X) (S : Finset X)
    (hS : ∀ y, y ∈ S ↔ y ∈ A ∧ ∃ g : Γ, g • x = y) :
    (hits Γ A x).ncard = S.card * {g : Γ | g • x = x}.ncard := by
  let u (y : X) := if h : ∃ g : Γ, g • x = y then h.choose else (1 : Γ)
  have hu (y : X) (hy : y ∈ S) : u y • x = y := by
    have h := ((hS y).mp hy).2
    simp [u, h, h.choose_spec]
  rw [← Set.ncard_coe_finset, ← Set.ncard_prod]
  symm
  apply Set.ncard_congr (fun p _ => u p.1 * p.2)
  · rintro ⟨y,g⟩ ⟨hy,hg⟩
    change (u y * g) • x ∈ A
    change g • x = x at hg
    rw [mul_smul, hg, hu y hy]
    exact ((hS y).mp hy).1
  · rintro ⟨y,g⟩ ⟨z,k⟩ ⟨hy,hg⟩ ⟨hz,hk⟩ he
    change u y * g = u z * k at he
    change g • x = x at hg
    change k • x = x at hk
    have he' := congrArg (fun t => t • x) he
    simp only [mul_smul, hg, hk, hu y hy, hu z hz] at he'
    subst z
    rw [mul_left_cancel he]
  · intro g hg
    have hy := (hS (g • x)).mpr ⟨hg, g, rfl⟩
    refine ⟨(g • x,(u (g • x))⁻¹*g), ⟨hy, ?_⟩, mul_inv_cancel_left _ _⟩
    change ((u (g • x))⁻¹ * g) • x = x
    rw [mul_smul, inv_smul_eq_iff, hu _ hy]

theorem sum_distinct_weight (A : Set X) (x : X) (S : Finset X) (hne : S.Nonempty)
    (hS : ∀ y, y ∈ S ↔ y ∈ A ∧ ∃ g : Γ, g • x = y) :
    ∑ y ∈ S, weight Γ A y = ({g : Γ | g • x = x}.ncard : ℝ)⁻¹ := by
  rw [sum_congr rfl (g := fun _ => ((hits Γ A x).ncard : ℝ)⁻¹) (fun y hy => by
    obtain ⟨hyA,g,rfl⟩ := (hS y).mp hy
    rw [weight, ite_eq_left hyA, ncard_hits_smul])]
  rw [sum_const, nsmul_eq_mul, ncard_hits Γ A x S hS, Nat.cast_mul, mul_inv]
  have h : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

variable [TopologicalSpace X]

def transportFinite (A : Set X) (x : X) : Prop :=
  ∃ T : Finset Γ, ∀ᶠ y in 𝓝 x, hits Γ A y ⊆ T

theorem continuous_weight_at (A : Set X) (x : X)
    (ht : transportFinite Γ A x)
    (hc : ∀ g : Γ, ∀ᶠ y in 𝓝 x, g • y ∈ A ↔ g • x ∈ A) :
    ContinuousAt (weight Γ A) x := by
  obtain ⟨T,hT⟩ := ht
  have hTx := hT.self_of_nhds
  have hEq : ∀ᶠ y in 𝓝 x, ∀ g ∈ T, g • y ∈ A ↔ g • x ∈ A :=
    T.eventually_all.mpr fun g _ => hc g
  refine Filter.EventuallyEq.continuousAt (y := weight Γ A x) ?_
  filter_upwards [hT, hEq, hc 1] with y hy he h1
  have hsets : hits Γ A y = hits Γ A x := by
    ext g
    exact ⟨fun hg => (he g (hy hg)).mp hg, fun hg => (he g (hTx hg)).mpr hg⟩
  simp only [one_smul] at h1
  simp only [weight, hsets, h1]

omit [TopologicalSpace X] in
theorem weight_vanish {A : Set X} {x : X} (hx : x ∉ A) : weight Γ A x = 0 :=
  ite_eq_right hx

theorem ae_continuous_weight [Countable Γ] [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (ht : ∀ᵐ x ∂μ, transportFinite Γ A x)
    (hc : ∀ g : Γ, ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, g • y ∈ A ↔ g • x ∈ A) :
    ∀ᵐ x ∂μ, ContinuousAt (weight Γ A) x := by
  filter_upwards [ht, ae_all_iff.mpr hc] with x hx h using continuous_weight_at Γ A x hx h

section Residues
variable {I : Type} [Fintype I] [Countable Γ] [MulAction Γ (I → ℝ)]

theorem tendsto_weight_coset (A : Set (I → ℝ)) (L : ℝ) (hL : ∀ x ∈ A, ‖x‖ ≤ L)
    (ht : ∀ᵐ x ∂volume, transportFinite Γ A x)
    (hc : ∀ g : Γ, ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, g • y ∈ A ↔ g • x ∈ A)
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (m : ℕ) [NeZero m] (r : I → ZMod m) :
    Tendsto (fun n => (∑' z : I → ℤ, weight Γ A
      (fun i => ((m : ℝ) * z i + (r i).val) / R n)) / R n ^ Fintype.card I)
      atTop (𝓝 ((∫ x, weight Γ A x) / (m : ℝ) ^ Fintype.card I)) :=
  tendsto_coset (fun x hx => weight_vanish Γ (mt (hL x) hx.not_ge))
    (weight_le Γ A) (ae_continuous_weight Γ volume A ht hc) R hR m r

end Residues

end TwoMarked.RealCount




