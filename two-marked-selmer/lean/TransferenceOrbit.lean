import TransferenceRows
import OrbitFlags
import TransferenceSum

/-! # Pullback of the determinant-p transformation to the sixteen flag coordinates -/

namespace TwoMarked.Orbit

open Matrix hiding J
open TwoMarked.Flags TwoMarked.Transference Finset
open scoped Classical

theorem eval_transform (g : Fin 4 → Small ℤ) (B : Mat ℤ) (i j : Fin 4) :
    Flags.eval (pack B) (fun k => g k (bits (i,j) k)) = transform g B i j := by
  rw [eval_pack, transform]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  simp [pair, bits, Matrix.transpose_apply]
  ring

theorem endpoint_of_transform {p : ℕ} [Fact p.Prime] {g : Fin 4 → Small ℤ}
    {B B' : Mat ℤ} {R : ℝ} (hd : ∀ i, |(g i).det| = p)
    (he : transform g B = (p : ℤ)^2 • B')
    (hb : ∀ i j k, |(g i j k : ℝ)| ≤ R)
    (hr : 2 * R * (p : ℝ)^((49 : ℝ)/100) ≤ p) :
    ∃ ℓ : Flag p, Balanced ℓ ∧ pack B ∈ L ℓ := by
  refine endpoint_flag (M := fun i j k => g i j k) ?_ ?_ hb hr
  · intro i
    simpa [Matrix.det_fin_two, wedge, mul_comm] using hd i
  · intro b
    obtain ⟨⟨i,j⟩, rfl⟩ := bits.surjective b
    rw [eval_transform g B i j, he]
    exact ⟨B' i j, by simp [Matrix.smul_apply]⟩

/-- The full balanced family, with the p=0 slot left empty since the
projective chart uses ZMod p and is finite only for positive p. -/
noncomputable def balancedFlags (p : ℕ) : Finset (Flag p) :=
  if hp : p ≠ 0 then
    letI : NeZero p := ⟨hp⟩
    univ.filter Balanced
  else ∅

@[simp]
theorem mem_balancedFlags {p : ℕ} [Fact p.Prime] {x : Flag p} :
    x ∈ balancedFlags p ↔ Balanced x := by
  simp [balancedFlags, (Fact.out : p.Prime).ne_zero]

/-- An integral endpoint at prime p with entry bound R. -/
def paired (p : ℕ) (B : Mat ℤ) (R : ℝ) : Prop :=
  ∃ (g : Fin 4 → Small ℤ) (B' : Mat ℤ), (∀ i, |(g i).det| = p) ∧
    transform g B = (p : ℤ)^2 • B' ∧ (∀ i j k, |(g i j k : ℝ)| ≤ R)

/-- Count distinct bounded source tensors through the congruence lattices.
The witnesses at the second endpoint need never be counted. -/
theorem count_paired (P : Finset ℕ) (E : Finset (Mat ℤ)) {U : ℝ} (hu : 0 ≤ U)
    (hbound : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ U)
    (he : ∀ B ∈ E, ∃ p ∈ P, p.Prime ∧
       ∃ R, paired p B R ∧ 2 * R * (p : ℝ)^((49 : ℝ)/100) ≤ p) :
    (E.card : ℝ) ≤ ∑ p ∈ P, ∑ x ∈ balancedFlags p, (N (L x) U : ℝ) := by
  let S (p : ℕ) := (balancedFlags p).biUnion fun x => points (L x) ⌊U⌋₊
  have hm : E.card ≤ (P.biUnion S).card := by
    apply Finset.card_le_card_of_injOn pack
    · intro B hB
      obtain ⟨p, hp, hpr, R, ⟨g, B', hd, h, hR⟩, hr⟩ := he B hB
      let : Fact p.Prime := ⟨hpr⟩
      obtain ⟨x, hx, hL⟩ := endpoint_of_transform hd h hR hr
      refine mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr
        ⟨x, mem_balancedFlags.mpr hx, (mem_real_box hu).mpr ⟨?_, hL⟩⟩⟩
      intro i
      exact hbound B hB _ _
    · exact coordinates.injective.injOn
  have h : E.card ≤ ∑ p ∈ P, ∑ x ∈ balancedFlags p, N (L x) U :=
    hm.trans (Finset.card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
  exact_mod_cast h

/-- Scale comparison for the entry bound obtained from the two quartics.
The exponent a in the application is 3z/4 + 72τ. -/
theorem paired_scale {D H a β : ℝ} {p : ℕ} (hH : 1 ≤ H)
    (hp : H^β ≤ p) (hk : 2 * D ≤ H^(β/100 - a)) :
    2 * (D * H^a * (p : ℝ)^((1 : ℝ)/2)) * (p : ℝ)^((49 : ℝ)/100) ≤ p := by
  have hh : 0 < H := by linarith
  have hq : 0 < (p : ℝ) := lt_of_lt_of_le (by positivity) hp
  have h₁ : 2 * D * H^a ≤ (p : ℝ)^((1 : ℝ)/100) := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ H^a)).trans ?_
    rw [← Real.rpow_add hh, sub_add_cancel, show β/100 = β*((1 : ℝ)/100) by ring,
      Real.rpow_mul hh.le]
    exact Real.rpow_le_rpow (by positivity) hp (by norm_num)
  calc
    _ = 2 * D * H^a * ((p : ℝ)^((1 : ℝ)/2) * (p : ℝ)^((49 : ℝ)/100)) := by ring
    _ ≤ (p : ℝ)^((1 : ℝ)/100) * ((p : ℝ)^((1 : ℝ)/2) * (p : ℝ)^((49 : ℝ)/100)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := by rw [← Real.rpow_add hq, ← Real.rpow_add hq]; norm_num

open Filter Topology

/-- Counting distinct endpoint tensors through H^1.499. Both endpoints
are integral and the entry bound is the only real distortion input. -/
theorem paired_count1499 (P : Finset ℕ) (E : Finset (Mat ℤ)) {H C D I β τ a : ℝ}
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : Incidence1499 P balancedFlags H β I)
    (hk : 2 * D ≤ H^(β/100 - a))
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (he : ∀ B ∈ E, ∃ p ∈ P, p.Prime ∧ paired p B (D * H^a * (p : ℝ)^((1 : ℝ)/2))) :
    (E.card : ℝ) / H^8 ≤ transferenceConstant C I * H^(-β/35976) := by
  refine le_trans ?_ (through1499 P balancedFlags hH hC hi hβ hτ hcost hP hI)
  have hh : 0 < H := by linarith
  have hc : 0 < C := by linarith
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply count_paired P E (by positivity) hb
  intro B hB
  obtain ⟨p,hp,hprime,h⟩ := he B hB
  exact ⟨p,hp,hprime,_,h,paired_scale hH (hP p hp).1 hk⟩

theorem paired_limit1499 (P : ℝ → Finset ℕ) (E : ℝ → Finset (Mat ℤ)) {C D I β τ a : ℝ}
    (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (ha : a < β/100)
    (hP : ∀ᶠ H in atTop, ∀ p ∈ P H, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : ∀ᶠ H in atTop, Incidence1499 (P H) balancedFlags H β I)
    (hb : ∀ᶠ H in atTop, ∀ B ∈ E H, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (he : ∀ᶠ H in atTop, ∀ B ∈ E H, ∃ p ∈ P H, p.Prime ∧
      paired p B (D * H^a * (p : ℝ)^((1 : ℝ)/2))) :
    Tendsto (fun H : ℝ => ((E H).card : ℝ) / H^8) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by positivity : 0 < β/35976)).const_mul
    (transferenceConstant C I)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  have hk := (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop (2*D))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hP, hI, hk, hb, he] with H hH hP' hI' hk' hb' he'
  simpa only [neg_div] using
    paired_count1499 (P H) (E H) hH hC hi hβ hτ hcost hP' hI' hk' hb' he'

end TwoMarked.Orbit

#print axioms TwoMarked.Orbit.endpoint_of_transform
#print axioms TwoMarked.Orbit.paired_limit1499

