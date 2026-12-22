import OrdinaryRows
import OrdinarySpacing

/-!
# Prime squares on one row

Simple roots lift at most once. A repeated root is possible only at a
prime dividing the row invariant. Even the triple-root condition, which
has no upper bound on the prime, forces this exceptional alternative.
-/

noncomputable section
namespace TwoMarked.Ordinary
open Finset Frequency
open scoped Classical

def Square (p : ℕ) (x : Label) : Prop := p^2 ∣ (model x).Δ.natAbs

theorem square_iff (p : ℕ) (a b r s : ℤ) :
    Square p (a,b,r,s) ↔ (p:ℤ)^2 ∣ discr a b r s := by
  unfold Square discr
  rw [← Int.natCast_dvd, Nat.cast_pow]

def slots (B : ℕ) (x : Row) (p : ℕ) :=
  (box B).filter (fun b => Square p (label x b))

theorem slots_card {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (B : ℕ) (x : Row) :
    ((slots B x p).card : ℝ) ≤ 4 * (2*B / (p:ℝ) + 1) := by
  refine row_count (a := x.1) (r := x.2.1) (s := x.2.2) hp h3 _ (filter_subset ..) ?_
    (fun _ _ _ _ h => h)
  intro b hb
  exact (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans
    ((square_iff p x.1 b x.2.1 x.2.2).mp (mem_filter.mp hb).2)

theorem simple_slots {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (B : ℕ) (x : Row)
    (he : ¬ (p:ℤ) ∣ rowValue x) :
    ((slots B x p).card : ℝ) ≤ 4 * (2*B / (p:ℝ)^2 + 1) := by
  have hd : ∀ b ∈ slots B x p, (p:ℤ)^2 ∣ discr x.1 b x.2.1 x.2.2 :=
    fun b hb => (square_iff p x.1 b x.2.1 x.2.2).mp (mem_filter.mp hb).2
  rw [← Nat.cast_pow]
  refine row_count (a := x.1) (r := x.2.1) (s := x.2.2) hp h3 _ (filter_subset ..) ?_ ?_
  · exact fun b hb => (dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans (hd b hb)
  · intro b hb c hc ht
    rw [Nat.cast_pow]
    exact lift_spacing hp h3 (hd b hb) (hd c hc) he ht

theorem inverse_squares {K P : ℕ} (hK : 0 < K) (S : Finset ℕ) (hs : S ⊆ Ioc K P) :
    ∑ p ∈ S, 1/(p:ℝ)^2 ≤ 1/(K:ℝ) := by
  by_cases h : K ≤ P
  · let f (p : ℕ) := -1 / ((p:ℝ)-1)
    have hi : S ⊆ Ico (K+1) (P+1) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_Ioc.mp (hs hp)
      exact mem_Ico.mpr ⟨ha, Nat.lt_succ_of_le hb⟩
    refine (sum_le_sum_of_subset_of_nonneg hi (by intros; positivity)).trans ?_
    calc
      _ ≤ ∑ p ∈ Ico (K+1) (P+1), (f (p+1)-f p) := by
        refine sum_le_sum fun p hp => ?_
        have hl : 1 < p := by have := (mem_Ico.mp hp).1; omega
        have hp' : 1 < (p : ℝ) := by exact_mod_cast hl
        have hp'' := sub_pos.mpr hp'
        have hp0 : 0 < (p:ℝ) := by linarith
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp
        linarith
      _ = f (P+1)-f (K+1) := sum_Ico_sub _ (by omega)
      _ ≤ _ := by
        simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
        have ht : (0:ℝ) ≤ 1/P := by positivity
        linarith
  · have h0 : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ha,hb⟩ := mem_Ioc.mp (hs hp)
      omega
    rw [h0, sum_empty]
    positivity

def badPrimes (H : ℕ) (x : Row) :=
  (rowValue x).natAbs.primeFactors.filter (fun p => H < p)

theorem bad_card {H : ℕ} (hH : 32 ≤ H) {x : Row} (hx : x ∈ rowSet H)
    (he : rowValue x ≠ 0) : (badPrimes H x).card ≤ 24 := by
  have he' : 0 < (rowValue x).natAbs := Int.natAbs_pos.mpr he
  have hsize : (rowValue x).natAbs ≤ H^24 := by
    have ht : 2000000 ≤ H^10 :=
      le_trans (by decide : 2000000 ≤ 32^10) (Nat.pow_le_pow_left hH _)
    calc
      _ ≤ 2000000 * H^14 := exceptional_size (a := x.1) (r := x.2.1) (s := x.2.2) hx
      _ ≤ H^10 * H^14 := Nat.mul_le_mul_right _ ht
      _ = _ := by rw [← pow_add]
  apply (Nat.pow_le_pow_iff_right (a := H) (by omega)).mp
  calc
    _ = ∏ _ ∈ badPrimes H x, H := (prod_const _).symm
    _ ≤ ∏ p ∈ badPrimes H x, p := prod_le_prod (fun p hp => (mem_filter.mp hp).2.le)
    _ ≤ (rowValue x).natAbs := Nat.le_of_dvd he' <|
      (prod_dvd_prod_of_subset _ _ id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd _)
    _ ≤ H^24 := hsize


def simplePrimes (K B : ℕ) (x : Row) :=
  (Ioc K (B/K)).filter (fun p : ℕ => p.Prime ∧ ¬ (p:ℤ) ∣ rowValue x)

theorem union_bound {α : Type} [DecidableEq α] (S : Finset ℕ) (f : ℕ → Finset α) :
    ((S.biUnion f).card : ℝ) ≤ ∑ p ∈ S, ((f p).card : ℝ) := by
  exact_mod_cast card_biUnion_le

theorem simple_bound {K B : ℕ} (hK : 3 ≤ K) (x : Row) :
    (((simplePrimes K B x).biUnion (slots B x)).card : ℝ) ≤ 12*B/(K:ℝ) := by
  let S := simplePrimes K B x
  have hs : S ⊆ Ioc K (B/K) := filter_subset ..
  have hsc : (S.card:ℝ) ≤ (B:ℝ)/K := by
    refine le_trans ?_ (Nat.cast_div_le (m := B) (n := K))
    exact Nat.cast_le.mpr ((card_le_card hs).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le ..))
  have hsum := inverse_squares (by omega : 0 < K) S hs
  refine (union_bound S _).trans ?_
  calc
    _ ≤ ∑ p ∈ S, (8*(B:ℝ) * (1/(p:ℝ)^2) + 4) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hi,hpr,he⟩ := mem_filter.mp hp
      refine (simple_slots hpr (lt_of_le_of_lt hK (mem_Ioc.mp hi).1) B x he).trans ?_
      exact le_of_eq (by ring)
    _ = 8*(B:ℝ) * (∑ p ∈ S, 1/(p:ℝ)^2) + S.card*4 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ 8*(B:ℝ) * (1/K) + ((B:ℝ)/K)*4 := by gcongr
    _ = _ := by ring

theorem bad_bound {K B H : ℕ} (hK : 3 ≤ K) (hH : 32 ≤ H) (hk : K ≤ H) (hb : K ≤ B)
    {x : Row} (hx : x ∈ rowSet H) (he : rowValue x ≠ 0) :
    (((badPrimes H x).biUnion (slots B x)).card : ℝ) ≤ 288*B/(K:ℝ) := by
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hle : (1:ℝ) ≤ B / (K:ℝ) := (one_le_div hk0).mpr (Nat.cast_le.mpr hb)
  refine (union_bound _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ badPrimes H x, (12*(B:ℝ)/K) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hm,hgt⟩ := mem_filter.mp hp
      have hpr := (Nat.mem_primeFactors.mp hm).1
      have hkp := (hk.trans hgt.le)
      refine (slots_card hpr (by omega) B x).trans ?_
      calc
        _ ≤ 4 * (2*(B:ℝ)/K + B/(K:ℝ)) := by gcongr
        _ = _ := by ring
    _ ≤ 24 * (12*(B:ℝ)/K) := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast bad_card hH hx he
    _ = _ := by ring

/-- This includes the triple-root case at primes of arbitrary size. -/
def Large (H K : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ H < p ∧ Square p x ∧ (p*K ≤ H^3 ∨ p ∣ (model x).c₄.natAbs)

theorem large_row {K H : ℕ} (hK : 3 ≤ K) (hH : 32 ≤ H) (hk : K ≤ H)
    {x : Row} (hx : x ∈ rowSet H) (he : rowValue x ≠ 0) :
    (((box (H^3)).filter (fun b => Large H K (label x b))).card : ℝ)
      ≤ 300 * (H:ℝ)^3/K := by
  have hb : K ≤ H^3 := hk.trans (Nat.le_self_pow (by decide) H)
  let A := (simplePrimes K (H^3) x).biUnion (slots (H^3) x)
  let B := (badPrimes H x).biUnion (slots (H^3) x)
  have hsubset : (box (H^3)).filter (fun b => Large H K (label x b)) ⊆ A ∪ B := by
    intro b hb'
    obtain ⟨hm,p,hpr,hgt,hsq,hcase⟩ := mem_filter.mp hb'
    have hs : b ∈ slots (H^3) x p := mem_filter.mpr ⟨hm,hsq⟩
    by_cases h : (p:ℤ) ∣ rowValue x
    · exact mem_union_right _ <| mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hpr,Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr he⟩,hgt⟩, hs⟩
    · have hp := hk.trans_lt hgt
      have hu : p*K ≤ H^3 := by
        rcases hcase with hh | hh
        · exact hh
        · have hsq' := (square_iff p x.1 b x.2.1 x.2.2).mp hsq
          exact False.elim (h <| triple_exceptional hpr (by omega)
            ((dvd_pow (dvd_refl _) (by decide : 2 ≠ 0)).trans hsq') (Int.natCast_dvd.mpr hh))
      exact mem_union_left _ <| mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hp,(Nat.le_div_iff_mul_le (by omega)).mpr hu⟩,hpr,h⟩, hs⟩
  refine (Nat.cast_le.mpr ((card_le_card hsubset).trans (card_union_le A B))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (simple_bound (B := H^3) hK x) (bad_bound hK hH hk hb hx he)).trans ?_
  rw [Nat.cast_pow]
  exact le_of_eq (by ring)

end TwoMarked.Ordinary
