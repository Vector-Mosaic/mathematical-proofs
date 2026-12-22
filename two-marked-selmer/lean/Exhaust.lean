import Coverage
import Selmer
import Frequency
import Witness

/-!
# Positivity and the sharp upper bound

The only upper bound used here is over the full family. For any finite
congruence condition, apply exhaustion separately to the condition and its
complement. Their lower bounds add to the sharp global upper bound, hence
both are equalities. This is why no uniform error in the modulus is needed.
-/

noncomputable section
open Filter Topology Finset TwoMarked.Coverage
open scoped Classical
namespace TwoMarked.Exhaust

abbrev allLabels := below Set.univ

abbrev red := Frequency.residue

def cut {m : ℕ} (U : Finset (Quad m)) : Set Label :=
  {x | red m x ∈ U}

theorem filter_cut {m : ℕ} (U : Finset (Quad m)) (n : ℕ) :
    below (cut U) n = (allLabels n).filter (fun x => red m x ∈ U) := by
  ext x
  simp [allLabels, mem_below, cut, and_comm, and_assoc]

/-- Keep the *whole-family* denominator, even on a subfamily. -/
def mass (s : Label → ℝ) {m : ℕ} (U : Finset (Quad m)) (n : ℕ) : ℝ :=
  (∑ x ∈ below (cut U) n, s x) / (allLabels n).card

theorem mass_sum (s : Label → ℝ) {m : ℕ} (U : Finset (Quad m)) (n : ℕ) :
    mass s U n = ∑ i ∈ U, mass s {i} n := by
  unfold mass
  simp only [filter_cut, mem_singleton, sum_filter]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [sum_ite_eq]

theorem mass_compl (s : Label → ℝ) {m : ℕ} [NeZero m] (U : Finset (Quad m)) (n : ℕ) :
    mass s U n + mass s Uᶜ n = avg (allLabels n) s := by
  unfold mass avg
  simp only [filter_cut, mem_compl, sum_filter]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl (fun x _ => by split <;> simp_all)

theorem mass_mono (s : Label → ℝ) (hs : ∀ x, 0 ≤ s x)
    {D M : ℕ} (U : Finset (Quad D)) (G : Finset (Quad (D*M)))
    (h : ∀ u ∈ G, project D u ∈ U) (n : ℕ) :
    mass s G n ≤ mass s U n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hs x)
  simp only [filter_cut]
  intro x hx
  rcases mem_filter.mp hx with ⟨hb, hu⟩
  refine mem_filter.mpr ⟨hb,?_⟩
  rw [← show project D (red (D*M) x) = red D x from
    project_int (Nat.dvd_mul_right D M) _ _ _ _]
  exact h _ hu

def Good (A B : (p : ℕ) → Finset (Quad p)) (L : ℕ) {d : ℕ} (x : Quad d) :=
  ∃ q ℓ : ℕ, q.Prime ∧ ℓ.Prime ∧ L < q ∧ L < ℓ ∧ q ≠ ℓ ∧
    q ∣ d ∧ ℓ ∣ d ∧ project q x ∈ A q ∧ project ℓ x ∈ B ℓ

def Lower (s : ℕ → ℝ) (a : ℝ) := ∀ b < a, ∀ᶠ n in atTop, b < s n

/-- One congruence class at a time. -/
theorem mass_finite (s : Label → ℝ) {d : ℕ} [NeZero d]
    (G : Finset (Quad d))
    (he : ∀ x ∈ G, Tendsto (fun n => avg (below (cut {x}) n) s) atTop (𝓝 12)) :
    Tendsto (mass s G) atTop (𝓝 (12 * density G)) := by
  have h : ∀ x ∈ G, Tendsto (mass s {x}) atTop (𝓝 ((1 / (d : ℝ)^4)*12)) := by
    intro x hx
    have hm := (Frequency.tendsto_residue d x).mul (he x hx)
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    have hh := mul_avg_card (below (cut {x}) n) s (allLabels n).card
    simpa only [mass, filter_cut, mem_singleton] using hh
  rw [show mass s G = fun n => ∑ i ∈ G, mass s {i} n from funext (mass_sum s G)]
  have ht := tendsto_finsetSum G h
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  convert ht using 2
  unfold density
  ring

theorem lower_cylinder (s : Label → ℝ) (hs : ∀ x, 0 ≤ s x)
    (A B : (p : ℕ) → Finset (Quad p)) (L : ℕ)
    (hA : ∀ p > L, p.Prime → p^4 ≤ 32 * (A p).card)
    (hB : ∀ p > L, p.Prime → p^4 ≤ 6 * (B p).card)
    (hw : ∀ (d : ℕ) [NeZero d] (x : Quad d), Good A B L x →
      Tendsto (fun n => avg (below (cut {x}) n) s) atTop (𝓝 12))
    {D : ℕ} [NeZero D] (U : Finset (Quad D)) :
    Lower (mass s U) (12 * density U) := by
  intro r hr
  by_cases hn : U.Nonempty
  · have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (31/32:ℝ)) (by norm_num) (by norm_num)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5/6:ℝ)) (by norm_num) (by norm_num))
    have ht := (hz.const_sub 1).const_mul (12 * density U)
    rw [add_zero,sub_zero,mul_one] at ht
    obtain ⟨m,hm⟩ := ((tendsto_order.mp ht).1 r hr).exists
    obtain ⟨M,hM,G,_,hg,_,hmc⟩ := coverage_inside A B L hA hB U hn m
    have eg : ∀ x ∈ G, Good A B L x := by
      intro x hx
      obtain ⟨_,q,ℓ,hq,hℓ,hL,hL',hne,hd,hd',ht₁,ht₂⟩ := hg x hx
      exact ⟨q,ℓ,hq,hℓ,hL,hL',hne,hd.trans (Nat.dvd_mul_left _ _),
        hd'.trans (Nat.dvd_mul_left _ _),ht₁,ht₂⟩
    have hlim := mass_finite s G (fun x hx => hw _ x (eg x hx))
    have hg' : r < 12 * density G := by
      apply lt_of_lt_of_le hm
      calc
        _ ≤ 12 * density U * (G.card / ((U.card:ℝ) * (M:ℝ)^4) : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by linarith only [hmc])
            (mul_nonneg (by norm_num) (density_nonneg _))
        _ = _ := by
          have huu : (U.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hn
          simp only [density, Nat.cast_mul, mul_pow]
          field_simp
    exact ((tendsto_order.mp hlim).1 r hg').mono fun n hb =>
      hb.trans_le (mass_mono s hs U G (fun x hx => (hg x hx).1) n)
  · rw [not_nonempty_iff_eq_empty.mp hn] at hr ⊢
    simp only [density, card_empty, Nat.cast_zero, zero_div, mul_zero] at hr
    exact Eventually.of_forall fun n => hr.trans_le
      (div_nonneg (sum_nonneg (fun x _ => hs x)) (by positivity))

def testA (p : ℕ) : Finset (Quad p) :=
  if hp : p.Prime then @Witness.splitGood p ⟨hp⟩ else ∅

def testB (p : ℕ) : Finset (Quad p) :=
  if hp : p.Prime then @Witness.irredGood p ⟨hp⟩ else ∅

theorem testA_card (p : ℕ) (h : 100 < p) (hp : p.Prime) :
    p^4 ≤ 32 * (testA p).card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [testA, dite_eq_left hp]
  exact Witness.splitDensity h

theorem testB_card (p : ℕ) (h : 100 < p) (hp : p.Prime) :
    p^4 ≤ 6 * (testB p).card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [testB, dite_eq_left hp]
  exact Witness.irredDensity h

/-- Both witnessing primes are strictly greater than 100. -/
abbrev Witnessed {m : ℕ} (u : Quad m) : Prop := Good testA testB 100 u

abbrev unitFamily {m : ℕ} (u : Quad m) := below (cut {u})

theorem mass_limit (s : Label → ℝ) (hs : ∀ x, 0 ≤ s x)
    (hup : Upper (fun n => avg (allLabels n) s) 12)
    (hw : ∀ (d : ℕ) [NeZero d] (x : Quad d), Witnessed x →
      Tendsto (fun n => avg (unitFamily x n) s) atTop (𝓝 12))
    {D : ℕ} [NeZero D] (U : Finset (Quad D)) :
    Tendsto (mass s U) atTop (𝓝 (12 * density U)) := by
  have hlo := lower_cylinder s hs testA testB 100 testA_card testB_card hw U
  have hrest := lower_cylinder s hs testA testB 100 testA_card testB_card hw Uᶜ
  rw [density_compl] at hrest
  refine tendsto_order.mpr ⟨hlo, ?_⟩
  intro r hr
  let ε := (r - 12 * density U) / 2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [hup (12+ε) (by linarith), hrest (12*(1-density U)-ε)
    (by linarith)] with n ht hc
  change avg _ _ < _ at ht
  rw [← mass_compl s U n] at ht
  unfold ε at *
  linarith

theorem cylinder_limit (s : Label → ℝ) (hs : ∀ x, 0 ≤ s x)
    (hup : Upper (fun n => avg (allLabels n) s) 12)
    (hw : ∀ (d : ℕ) [NeZero d] (x : Quad d), Witnessed x →
      Tendsto (fun n => avg (unitFamily x n) s) atTop (𝓝 12))
    {D : ℕ} [NeZero D] (U : Finset (Quad D)) (hU : U.Nonempty) :
    Tendsto (fun n => avg (below (cut U) n) s) atTop (𝓝 12) := by
  have hd : 0 < density U := by
    have hc : 0 < U.card := card_pos.mpr hU
    unfold density
    have hp := NeZero.pos D
    positivity
  have ht : Tendsto (fun n => ((below (cut U) n).card : ℝ) / (allLabels n).card)
      atTop (𝓝 (density U)) := by
    simp_rw [filter_cut]
    exact Frequency.tendsto_union D U
  have h := (mass_limit s hs hup hw U).div ht hd.ne'
  rw [mul_div_cancel_right₀ _ hd.ne'] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_order.mp ht).1 0 hd] with n hn
  have hn' : ((allLabels n).card : ℝ) ≠ 0 := by
    intro h
    simp only [h,div_zero,lt_self_iff_false] at hn
  exact div_div_div_cancel_right₀ hn' _ _

abbrev size (x : Label) : ℝ := (Selmer.order x : ℝ)

/-- The full-family limsup and the arithmetic sieve on single witnessed
residue classes suffice. No coverage hypotheses or counting asymptotics
on residue classes remain in this theorem. -/
theorem remove_witnesses
    (hup : Upper (fun n => avg (allLabels n) size) 12)
    (hm : ∀ (m : ℕ) [NeZero m] (x : Quad m), Witnessed x →
      MaskInputs (unitFamily x) Selmer.order)
    {D : ℕ} [NeZero D] (U : Finset (Quad D)) (hU : U.Nonempty) :
    Tendsto (fun n => avg (below (cut U) n) size) atTop (𝓝 12) := by
  apply cylinder_limit size (fun _ => Nat.cast_nonneg _) hup _ U hU
  intro m hm' x hx
  obtain ⟨v,b,w,A,B,T,C,h,hv,hb,ht,hc,ha,he⟩ := hm m x hx
  exact strict_to_mean _ Selmer.order (removeMasks _ v b w A B T C 2 h hv hb ht hc ha he)

theorem unrestricted
    (hup : Upper (fun n => avg (allLabels n) size) 12)
    (hm : ∀ (m : ℕ) [NeZero m] (x : Quad m), Witnessed x →
      MaskInputs (unitFamily x) Selmer.order) :
    Tendsto (fun n => (∑ x ∈ below Set.univ n, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
      (below Set.univ n).card) atTop (𝓝 12) := by
  have h := remove_witnesses hup hm (D := 1) Finset.univ Finset.univ_nonempty
  have hu : cut (univ : Finset (Quad 1)) = Set.univ := by ext x; simp [cut]
  rwa [hu] at h

end TwoMarked.Exhaust

#print axioms TwoMarked.Exhaust.unrestricted
#print axioms TwoMarked.Exhaust.remove_witnesses
