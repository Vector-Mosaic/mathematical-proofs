import OrdinarySieve

/-!
# The ordinary local sieve, uniformly up to the shortest side

On the two exceptional hypersurfaces we lose a factor p in the
b-coordinate. Counting the exceptional rows directly in a and s recoups
this loss, even when p² exceeds the shortest side of the height box.
-/

noncomputable section
namespace TwoMarked.Ordinary
open Finset Polynomial Frequency
open scoped Classical

def diagonalPoly (r : ℤ) : ℤ[X] :=
  C (-2) * X^3 + (-3 * C r * X^2 + 3 * C r ^ 2 * X + 2 * C r ^ 3)

theorem diagonal_eval (r s : ℤ) : (diagonalPoly r).eval s = diagonal r s := by
  simp [diagonalPoly, diagonal]
  ring

theorem diagonal_lead (r : ℤ) : (diagonalPoly r).leadingCoeff = -2 := by
  unfold diagonalPoly
  rw [leadingCoeff_add_of_degree_lt', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  apply degree_lt_degree
  rw [natDegree_C_mul (by norm_num : (-2:ℤ) ≠ 0), natDegree_X_pow]
  suffices h : _ ≤ 2 from Nat.lt_succ_of_le h
  compute_degree!

theorem exceptional_lead (u v : ℤ) : (exceptionalPoly u v).leadingCoeff = -1 := by
  unfold exceptionalPoly
  rw [leadingCoeff_add_of_degree_lt', leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  apply degree_lt_degree
  rw [natDegree_C_mul (by norm_num : (-1:ℤ) ≠ 0), natDegree_X_pow]
  suffices h : _ ≤ 7 from Nat.lt_succ_of_le h
  compute_degree!

theorem poly_box {p B d : ℕ} (hp : p.Prime) (hB : p ≤ B)
    (g : ℤ[X]) (hlead : ¬(p:ℤ) ∣ g.leadingCoeff) (hd : g.natDegree ≤ d)
    (A : Finset ℤ) (ha : A ⊆ box B) (hz : ∀ t ∈ A, (p:ℤ) ∣ g.eval t) :
    (A.card : ℝ) ≤ d * (3 * (B:ℝ) / p) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := g.map (Int.castRingHom (ZMod p))
  have hn : (Int.castRingHom (ZMod p)) g.leadingCoeff ≠ 0 := by
    rw [Int.coe_castRingHom, ne_eq, zmod_zero]
    exact hlead
  have hf : f ≠ 0 := by
    intro h
    have he : f.leadingCoeff = _ := leadingCoeff_map_of_leadingCoeff_ne_zero _ hn
    rw [h, leadingCoeff_zero] at he
    exact hn he.symm
  let π := fun t : ℤ => (t:ZMod p)
  have hh : Set.MapsTo π (A : Set ℤ) (f.roots.toFinset : Set (ZMod p)) := by
    intro t ht
    rw [mem_coe, Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
    change Polynomial.eval ((Int.castRingHom (ZMod p)) t) (g.map _) = 0
    rw [eval_map_apply, Int.coe_castRingHom, zmod_zero]
    exact hz t ht
  have hcnt : A.card ≤ d * (2*B/p + 1) := by
    rw [card_eq_sum_card_fiberwise hh]
    refine le_trans (sum_le_card_nsmul _ _ (2*B/p+1) ?_) ?_
    · intro t _
      apply spacing_count _ ((filter_subset _ _).trans ha)
      intro b hb c hc
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub b c p).mp
        ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (f.roots.toFinset_card_le.trans
        ((card_roots' f).trans (natDegree_map_le.trans hd)))
  refine (Nat.cast_le.mpr hcnt).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  calc
    _ ≤ ((2*B:ℕ):ℝ)/p + (B:ℝ)/p :=
      add_le_add Nat.cast_div_le ((one_le_div hp').mpr (Nat.cast_le.mpr hB))
    _ = _ := by push_cast; ring


theorem count_factor {p H : ℕ} (hp : p.Prime) (hH : p ≤ H) (u v : ℤ) :
    (((box H).filter (fun a => (p:ℤ) ∣ factor a u v)).card:ℝ) ≤ 24 * H/(p:ℝ) := by
  have hlead : ¬ (p:ℤ) ∣ (exceptionalPoly u v).leadingCoeff := by
    rw [exceptional_lead, Int.dvd_neg]
    exact fun h => hp.not_dvd_one (Int.natCast_dvd.mp h)
  refine (poly_box hp hH _ hlead (deg_exceptionalPoly u v).le _ (filter_subset ..) ?_).trans ?_
  · intro a ha
    rw [eval_exceptionalPoly]
    exact (mem_filter.mp ha).2
  · exact le_of_eq (by push_cast; ring)

theorem count_diagonal {p B : ℕ} (hp : p.Prime) (h3 : 3 < p) (hB : p ≤ B) (r : ℤ) :
    (((box B).filter (fun s => (p:ℤ) ∣ diagonal r s)).card:ℝ) ≤ 9 * B/(p:ℝ) := by
  have hlead : ¬ (p:ℤ) ∣ (diagonalPoly r).leadingCoeff := by
    rw [diagonal_lead, Int.dvd_neg]
    exact fun h => (Nat.not_le_of_lt (by omega : 2 < p)) (Nat.le_of_dvd (by decide)
      (Int.natCast_dvd.mp h))
  have hdeg : (diagonalPoly r).natDegree ≤ 3 := by unfold diagonalPoly; compute_degree!
  refine (poly_box hp hB _ hlead hdeg _ (filter_subset ..) ?_).trans ?_
  · intro s hs
    rw [diagonal_eval]
    exact (mem_filter.mp hs).2
  · exact le_of_eq (by push_cast; ring)


theorem prod_right {α β : Type} (A : Finset α) (B : Finset β)
    (P : α × β → Prop) [DecidablePred P] (k : ℝ)
    (h : ∀ a ∈ A, ((B.filter (fun b => P (a,b))).card : ℝ) ≤ k) :
    (((A ×ˢ B).filter P).card : ℝ) ≤ A.card * k := by
  rw [card_filter, sum_product, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ k ?_
  intro a ha
  rw [← card_filter]
  exact h a ha

theorem prod_left {α β : Type} (A : Finset α) (B : Finset β)
    (P : α × β → Prop) [DecidablePred P] (k : ℝ)
    (h : ∀ b ∈ B, ((A.filter (fun a => P (a,b))).card : ℝ) ≤ k) :
    (((A ×ˢ B).filter P).card : ℝ) ≤ B.card * k := by
  rw [card_filter, sum_product, sum_comm, Nat.cast_sum, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ k ?_
  intro b hb
  rw [← card_filter]
  exact h b hb

theorem box_bound {H : ℕ} (hH : 1 ≤ H) : ((box H).card : ℝ) ≤ 3*H := by
  exact_mod_cast (show (box H).card ≤ 3*H by rw [card_box]; omega)

theorem exceptional_mod {p H : ℕ} (hp : p.Prime) (h3 : 3 < p) (hH : p ≤ H) :
    (((rowSet H).filter (fun x => (p:ℤ) ∣ rowValue x)).card:ℝ)
      ≤ 249 * (H:ℝ)^5/p := by
  let A := (rowSet H).filter (fun x => (p:ℤ) ∣ factor x.1 (u x.2.1 x.2.2) (v x.2.1 x.2.2))
  let B := box H ×ˢ (hex (H^2)).filter (fun x => (p:ℤ) ∣ diagonal x.1 x.2)
  have hs : (rowSet H).filter (fun x => (p:ℤ) ∣ rowValue x) ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    unfold rowValue exceptional at h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h1⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp hm).1,
        mem_filter.mpr ⟨(mem_product.mp hm).2,h2⟩⟩)
  have hH' : 1 ≤ H := by omega
  have h2 : 1 ≤ H^2 := Nat.one_le_pow _ _ hH'
  have hh : p ≤ H^2 := hH.trans (Nat.le_self_pow (by decide) H)
  have hA : (A.card:ℝ) ≤ 7*(H:ℝ)^4 * (24 * H / p) := by
    refine (prod_left _ _ _ (24 * H / (p:ℝ)) ?_).trans ?_
    · exact fun z _ => count_factor hp hH (u z.1 z.2) (v z.1 z.2)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hex_size hH'
  have hB : (B.card:ℝ) ≤ 3*(H:ℝ) * (3*(H:ℝ)^2 * (9 * (H:ℝ)^2 / p)) := by
    unfold B
    rw [card_product, Nat.cast_mul, ← Nat.cast_pow]
    apply mul_le_mul (box_bound hH') _ (by positivity) (by positivity)
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
      (show hex (H^2) ⊆ box (H^2) ×ˢ box (H^2) from filter_subset ..)))).trans ?_
    refine (prod_right _ _ _ (9 * ((H^2:ℕ):ℝ) / p) ?_).trans ?_
    · exact fun r _ => count_diagonal hp h3 hh r
    · exact mul_le_mul_of_nonneg_right (box_bound h2) (by positivity)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le A B))).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hA hB).trans (le_of_eq (by ring))


theorem sum_rows (H : ℕ) (P : Label → Prop) (Q : Row → Prop)
    [DecidablePred P] [DecidablePred Q] (k l : ℝ) (hk : 0 ≤ k)
    (h : ∀ x ∈ rowSet H, ¬Q x →
      (((box (H^3)).filter (fun b => P (label x b))).card : ℝ) ≤ k)
    (hq : ∀ x ∈ rowSet H, Q x →
      (((box (H^3)).filter (fun b => P (label x b))).card : ℝ) ≤ l) :
    (((raw H).filter P).card : ℝ)
      ≤ (rowSet H).card * k + ((rowSet H).filter Q).card * l := by
  rw [row_sum, Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ rowSet H, (k + if Q x then l else 0) := by
      refine sum_le_sum fun x hx => ?_
      by_cases he : Q x
      · simp only [he, ite_true]
        exact (hq x hx he).trans (le_add_of_nonneg_left hk)
      · simp only [he, ite_false, add_zero]
        exact h x hx he
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]

theorem slot_rescale {p H : ℕ} (hp : 0 < p) (h : p ≤ H^3) :
    4 * (2*((H^3:ℕ):ℝ) / p + 1) ≤ 12 * (H:ℝ)^3 / p := by
  have h1 : 1 ≤ ((H^3:ℕ):ℝ) / p :=
    (one_le_div (by exact_mod_cast hp)).mpr (Nat.cast_le.mpr h)
  calc
    _ ≤ 4 * (2*((H^3:ℕ):ℝ) / p + ((H^3:ℕ):ℝ) / p) := by gcongr
    _ = _ := by push_cast; ring

/-- Uniform O(H⁸/p²), without a discrepancy term, for every prime 3 < p ≤ H. -/
theorem square_local {p H : ℕ} (hp : p.Prime) (h3 : 3 < p) (hH : p ≤ H) :
    (((raw H).filter (Square p)).card:ℝ) ≤ 3240 * (H:ℝ)^8/(p:ℝ)^2 := by
  have hH' : 1 ≤ H := by omega
  have h2 : p^2 ≤ H^3 := (Nat.pow_le_pow_left hH 2).trans
    (Nat.pow_le_pow_right hH' (by decide))
  have h1 : p ≤ H^3 := hH.trans (Nat.le_self_pow (by decide) H)
  have hs := sum_rows H (Square p) (fun x => (p:ℤ) ∣ rowValue x)
    (12 * (H:ℝ)^3 / (p:ℝ)^2) (12 * (H:ℝ)^3 / p) (by positivity)
  refine le_trans (hs ?_ ?_) ?_
  · intro x _ he
    refine (simple_slots hp h3 (H^3) x he).trans ?_
    simpa only [Nat.cast_pow] using slot_rescale (pow_pos hp.pos 2) h2
  · exact fun x _ _ => (slots_card hp h3 (H^3) x).trans (slot_rescale hp.pos h1)
  · have hr : ((rowSet H).card:ℝ) ≤ 21*(H:ℝ)^5 := by exact_mod_cast row_size hH'
    refine (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
      (mul_le_mul_of_nonneg_right (exceptional_mod hp h3 hH) (by positivity))).trans ?_
    exact le_of_eq (by ring)

theorem large_bound {K H : ℕ} (hK : 3 ≤ K) (hH : 32 ≤ H) (hk : K ≤ H) :
    (((raw H).filter (Large H K)).card:ℝ) ≤ 6549 * (H:ℝ)^8/K := by
  have hH' : 1 ≤ H := by omega
  have hs := sum_rows H (Large H K) (fun x => rowValue x = 0)
    (300 * (H:ℝ)^3/K) (3 * (H:ℝ)^3) (by positivity)
  refine le_trans (hs ?_ ?_) ?_
  · exact fun _ hx he => large_row hK hH hk hx he
  · intro x _ _
    refine (Nat.cast_le.mpr (card_filter_le ..)).trans ?_
    simpa only [Nat.cast_pow] using box_bound (Nat.one_le_pow 3 H hH')
  · have hr : ((rowSet H).card:ℝ) ≤ 21*(H:ℝ)^5 := by exact_mod_cast row_size hH'
    have he : (((rowSet H).filter (fun x => rowValue x = 0)).card:ℝ) ≤ 83*(H:ℝ)^4 := by
      exact_mod_cast exceptional_rows hH'
    refine (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
      (mul_le_mul_of_nonneg_right he (by positivity))).trans ?_
    apply (le_div_iff₀ (show 0 < (K:ℝ) by exact_mod_cast (show 0 < K by omega))).mpr
    rw [add_mul, mul_assoc (21*(H:ℝ)^5), div_mul_cancel₀ _
       (show (K:ℝ) ≠ 0 by exact_mod_cast (show K ≠ 0 by omega))]
    calc
      _ ≤ 21*(H:ℝ)^5 * (300*(H:ℝ)^3) + 83*(H:ℝ)^4 * (3*(H:ℝ)^3) * H := by gcongr
      _ = _ := by ring

end TwoMarked.Ordinary
