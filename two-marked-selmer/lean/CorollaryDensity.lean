import CorollaryProduct
import CorollaryPrime
import Ordinary

/-!
# Local square densities and positivity of the allowed family

Use the uniform ordinary-label bound at a *fixed* prime and let height
go to infinity. This recovers the needed estimate for the residue-space
fraction with exactly the same normalization as in the finite sieve.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust

def reduced {m : ℕ} (x : Quad m) : WeierstrassCurve (ZMod m) :=
  let r := x.2.2.1
  let s := x.2.2.2
  let h := -r-s
  ⟨x.1, 0, x.2.1, r*s + r*h + s*h, -(r*s*h)⟩

theorem delta_red (m : ℕ) (x : Label) :
    (reduced (red m x)).Δ = ((model x).Δ : ZMod m) := by
  have he : reduced (red m x) = (model x).map (Int.castRingHom (ZMod m)) := by
    simp [reduced,red,Frequency.residue,model,third,WeierstrassCurve.map]
  rw [he,WeierstrassCurve.map_Δ, Int.coe_castRingHom]

def squareClasses (p : ℕ) : Finset (Quad (p^2)) :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    univ.filter (fun u => (reduced u).Δ = 0)
  else ∅

/-- Fraction of all ordered quadruples modulo p² with zero discriminant. -/
def rho (p : ℕ) := density (squareClasses p)

theorem square_cut {p : ℕ} (hp : p.Prime) (x : Label) :
    x ∈ cut (squareClasses p) ↔ Ordinary.Square p x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  change red (p^2) x ∈ squareClasses p ↔ _
  rw [squareClasses, dite_eq_left hp, mem_filter, delta_red, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_dvd, Ordinary.Square]
  simp

theorem family_squares {p : ℕ} (hp : p.Prime) :
    Tendsto (fun H => (((family H).filter (Ordinary.Square p)).card:ℝ) / (family H).card)
      atTop (𝓝 (rho p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hu : Tendsto (fun H : ℕ => H^12) atTop atTop :=
    tendsto_atTop_mono (fun H : ℕ => Nat.le_self_pow (by decide : 12 ≠ 0) H) tendsto_id
  refine ((frequency (squareClasses p)).comp hu).congr' (Eventually.of_forall fun H => ?_)
  have he : below (cut (squareClasses p)) (H^12) = (family H).filter (Ordinary.Square p) := by
    ext x
    simp only [mem_below,square_cut hp,mem_filter,mem_height]
    tauto
  simp only [Function.comp_apply, he, allLabels, Frequency.family_eq_below]

theorem rho_bound {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : rho p ≤ 270 / (p:ℝ)^2 := by
  have hb : rho p * 12 ≤ 3240 / (p:ℝ)^2 := by
    refine le_of_tendsto ((family_squares hp).mul Frequency.tendsto_family) ?_
    filter_upwards [eventually_ge_atTop p, (tendsto_order.mp Frequency.tendsto_family).1 0
      (by norm_num)] with H hH hg
    have hn : ((family H).card:ℝ) ≠ 0 := by
      intro hz
      rw [hz,zero_div] at hg
      exact lt_irrefl _ hg
    have ha : family H ⊆ Frequency.raw H := by
      intro x hx
      obtain ⟨a,b,r,s,t,_⟩ := mem_family.mp hx
      exact Frequency.mem_raw.mpr ⟨a,b,r,s,t⟩
    have hle := (Nat.cast_le.mpr (card_le_card (filter_subset_filter
      (Ordinary.Square p) ha))).trans (Ordinary.square_local hp h3 hH)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn]
    apply (div_le_iff₀ (by have := hp.pos.trans_le hH; positivity)).mpr
    exact hle.trans (le_of_eq (by ring))
  linarith only [hb,show 3240/(p:ℝ)^2 = 270/(p:ℝ)^2*12 by ring]

namespace Tests
variable (T : Tests)

def Permits (Y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Y < p → ∀ x : Label, ¬Ordinary.Square p x → T.allows p x

def Large : Prop :=
  (∀ p : ℕ, p.Prime → 0 < density (T.accepted p)) ∧ ∃ Y, T.Permits Y

theorem loss_at {Y p : ℕ} (ht : T.Permits Y) (hp : p.Prime) (hY : Y < p) :
    1 - T.localRate p ≤ rho p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [localRate,ite_eq_left hp,← density_compl]
  apply le_of_tendsto_of_tendsto' (frequency (T.accepted p)ᶜ) (frequency (squareClasses p))
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨ha,hh,hd⟩ := mem_below.mp hx
  refine mem_below.mpr ⟨(square_cut hp x).mpr ?_,hh,hd⟩
  exact of_not_not (fun h => (mem_compl.mp ha) (ht p hp hY x h))

theorem loss_sum {Y L : ℕ} (ht : T.Permits Y) (hL : 3 ≤ L) (hy : Y ≤ L)
    (S : Finset ℕ) (hs : ∀ p ∈ S, L < p) :
    1 - ∏ p ∈ S, T.localRate p ≤ 270 * ∑ p ∈ S.filter Nat.Prime, 1/(p:ℝ)^2 := by
  have he : ∏ p ∈ S.filter Nat.Prime, T.localRate p = ∏ p ∈ S, T.localRate p := by
    apply prod_filter_of_ne
    intro p _ hp
    exact of_not_not (fun h => hp (ite_eq_right h))
  rw [← he,mul_sum]
  refine (T.deficit _).trans (sum_le_sum fun p hp => ?_)
  obtain ⟨hm,hpr⟩ := mem_filter.mp hp
  rw [mul_one_div]
  exact (T.loss_at ht hpr (hy.trans_lt (hs p hm))).trans
    (rho_bound hpr (hL.trans_lt (hs p hm)))


theorem partial_pos (h : T.Large) (L : ℕ) : 0 < T.partialRate L :=
  prod_pos fun p hp => h.1 p (Nat.prime_of_mem_primesBelow hp)

theorem rate_positive (h : T.Large) : 0 < T.rate := by
  obtain ⟨Y,ht⟩ := h.2
  let L := max 540 Y
  have hL : 540 ≤ L := le_max_left ..
  have hy : Y ≤ L := le_max_right ..
  refine lt_of_lt_of_le (half_pos (T.partial_pos h L)) (ge_of_tendsto T.tendsto_partial ?_)
  filter_upwards [eventually_ge_atTop L] with M hm
  let S := range (M+1) \ range (L+1)
  have hs : ∀ p ∈ S, L < p := by
    intro p hp
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hp).2 (mem_range.mpr (Nat.lt_succ_of_le h)))
  have hh : S.filter Nat.Prime ⊆ Ioc L M := by
    intro p hp
    have hp' := (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨hs p hp',Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hp').1)⟩
  have hc : 1 - ∏ p ∈ S, T.localRate p ≤ 270 * (1 / (L:ℝ)) :=
    (T.loss_sum ht (by omega) hy S hs).trans
      (mul_le_mul_of_nonneg_left (Ordinary.inverse_squares (by omega) _ hh) (by norm_num))
  have hge : 540 ≤ (L:ℝ) := by exact_mod_cast hL
  have hl : 270 * (1/(L:ℝ)) ≤ 1/2 := by
    rw [mul_one_div]
    exact (div_le_iff₀ (by linarith : 0 < (L:ℝ))).mpr (by linarith)
  have hk : (1:ℝ)/2 ≤ ∏ p ∈ S, T.localRate p := by linarith
  have hsub : range (L+1) ⊆ range (M+1) := range_mono (Nat.succ_le_succ hm)
  rw [T.partial_eq,T.partial_eq,← prod_sdiff hsub,div_eq_inv_mul,← one_div]
  exact mul_le_mul_of_nonneg_right hk (T.prod_bound _).1

end Tests

/-- At primes above Y retain exactly the labels with squarefree discriminant there. -/
def squareFree (Y : ℕ) : Tests where
  exponent _ := 2
  accepted p := if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    if Y < p then (squareClasses p)ᶜ else univ
  else ∅

theorem squareFree_allows (Y : ℕ) {p : ℕ} (hp : p.Prime) (x : Label) :
    (squareFree Y).allows p x ↔ (Y < p → ¬Ordinary.Square p x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Tests.allows,squareFree]
  simp only [dite_eq_left hp]
  by_cases h : Y < p
  · rw [ite_eq_left h,mem_compl,← square_cut hp]
    simp only [h,true_implies,cut,Set.mem_ofPred_eq]
  · rw [ite_eq_right h]
    simp [h]

theorem squareFree_rate (Y p : ℕ) :
    (squareFree Y).localRate p = if p.Prime ∧ Y < p then 1 - rho p else 1 := by
  rw [Tests.localRate]
  by_cases hp : p.Prime
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hp' := hp.pos
    simp only [hp,true_and,ite_true]
    dsimp only [squareFree]
    rw [dite_eq_left hp]
    by_cases hy : Y < p
    · rw [ite_eq_left hy,ite_eq_left hy,density_compl,rho]
    · rw [ite_eq_right hy,ite_eq_right hy,density,card_univ,card_quad,Nat.cast_pow,
        div_self (by positivity)]
  · simp [hp]

def product (Y : ℕ) := ∏' p : ℕ, if p.Prime ∧ Y < p then 1 - rho p else 1

theorem product_eq (Y : ℕ) : product Y = (squareFree Y).rate := by
  simp only [product, Tests.rate, squareFree_rate]

theorem product_loss {Y : ℕ} (hY : 3 ≤ Y) :
    1 - product Y ≤ 1080 * Real.log 4 / (Y * Real.log Y) := by
  have ht : (squareFree Y).Permits Y := by
    intro p hp _ x hx
    exact (squareFree_allows Y hp x).mpr fun _ => hx
  rw [product_eq]
  apply le_of_tendsto ((squareFree Y).tendsto_partial.const_sub 1)
  refine Eventually.of_forall fun M => ?_
  let S := (range (M+1)).filter (fun p => Y < p)
  have hs : ∀ p ∈ S, Y < p := fun p hp => (mem_filter.mp hp).2
  have he : ∏ p ∈ S, (squareFree Y).localRate p = (squareFree Y).partialRate M := by
    rw [Tests.partial_eq]
    apply prod_filter_of_ne
    intro p _ hp
    by_contra h
    exact hp (by rw [squareFree_rate]; simp [h])
  rw [← he]
  refine ((squareFree Y).loss_sum ht hY le_rfl S hs).trans ?_
  have h : ∀ p ∈ S.filter Nat.Prime, p.Prime ∧ Y < p :=
    fun p hp => ⟨(mem_filter.mp hp).2,hs p (mem_filter.mp hp).1⟩
  exact (mul_le_mul_of_nonneg_left (prime_tail (by omega) _ h) (by norm_num)).trans
    (le_of_eq (by ring))

end TwoMarked.Corollary
