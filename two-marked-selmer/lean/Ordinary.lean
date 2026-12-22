import OrdinaryLocal

/-!
# Unweighted square-discriminant and triple-root tails in the full height family

For any cutoff K → ∞ the proportion of nonsingular labels of height ≤ N
with p > K and p² | Δ tends to zero when restricted to p ≤ N^(9/50)
or p | c₄. The second alternative includes all triple-root reductions
at odd primes > 3, even when p is arbitrarily large.
-/

noncomputable section
namespace TwoMarked.Ordinary
open Finset Filter Topology Frequency
open scoped Classical

def squareBox (H p : ℕ) := (raw H).filter (Square p)

theorem small_sum {H : ℕ} (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ≤ H) :
    ((S.biUnion (squareBox H)).card:ℝ) ≤
      3240 * (H:ℝ)^8 * ∑ p ∈ S, 1/(p:ℝ)^2 := by
  refine (union_bound S _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr,h3,hH⟩ := h p hp
  simpa only [squareBox, mul_one_div] using square_local hpr h3 hH

def Sieve (H K : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ K < p ∧ Square p x ∧ (p*K ≤ H^3 ∨ p ∣ (model x).c₄.natAbs)

theorem sieve_count {K H : ℕ} (hK : 3 ≤ K) (hH : 32 ≤ H) (hk : K ≤ H) :
    (((raw H).filter (Sieve H K)).card:ℝ) ≤ 9789 * (H:ℝ)^8/K := by
  let S := (Ioc K H).filter Nat.Prime
  have hs : S ⊆ Ioc K H := filter_subset ..
  have hsub : (raw H).filter (Sieve H K) ⊆
      (S.biUnion (squareBox H)) ∪ ((raw H).filter (Large H K)) := by
    intro x hx
    obtain ⟨hm,p,hpr,hgt,hsq,hcase⟩ := mem_filter.mp hx
    rcases le_or_gt p H with hp | hp
    · exact mem_union_left _ <| mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hgt,hp⟩,hpr⟩, mem_filter.mpr ⟨hm,hsq⟩⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,p,hpr,hp,hsq,hcase⟩)
  have hp : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ≤ H := by
    intro p hm
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (hs hm)
    exact ⟨(mem_filter.mp hm).2,hK.trans_lt ha,hb⟩
  have h1 := (small_sum S hp).trans (mul_le_mul_of_nonneg_left
    (inverse_squares (by omega) S hs) (by positivity))
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add h1 (large_bound hK hH hk)).trans (le_of_eq (by ring))

def Tail (K N : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ K < p ∧ p^2 ∣ (model x).Δ.natAbs ∧
    (p^50 ≤ N^9 ∨ p ∣ (model x).c₄.natAbs)

theorem cutoff_product {N K H p : ℕ} (hk : K^50 ≤ N) (hh : N ≤ H^12) (h : 1 ≤ H)
    (hp : p^50 ≤ N^9) : p*K ≤ H^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 50 ≠ 0)).mp
  calc
    _ = p^50*K^50 := mul_pow ..
    _ ≤ N^9*N := Nat.mul_le_mul hp hk
    _ = N^10 := (pow_succ N 9).symm
    _ ≤ (H^12)^10 := Nat.pow_le_pow_left hh _
    _ = H^120 := (pow_mul H 12 10).symm
    _ ≤ H^150 := Nat.pow_le_pow_right h (by decide)
    _ = (H^3)^50 := pow_mul H 3 50

theorem tail_count {N K : ℕ} (hK : 3 ≤ K) (hk : K^50 ≤ N) (hH : 32 ≤ Nat.nthRoot 12 N) :
    (((below Set.univ N).filter (Tail K N)).card:ℝ) ≤
      2505984 * (Nat.nthRoot 12 N:ℝ)^8/K := by
  let h := Nat.nthRoot 12 N
  let H := h + 1
  have hh : 32 ≤ h := hH
  have h1 : 32 ≤ H := by unfold H; omega
  have ht : K ≤ h := (Nat.le_nthRoot_iff (by decide)).mpr
    ((Nat.pow_le_pow_right (by omega : 1 ≤ K) (by decide : 12 ≤ 50)).trans hk)
  have h2 : K ≤ H := ht.trans (Nat.le_succ _)
  have hn : N ≤ H^12 := (Nat.lt_pow_nthRoot_add_one (by decide) N).le
  have hs : (below Set.univ N).filter (Tail K N) ⊆ (raw H).filter (Sieve H K) := by
    intro x hx
    obtain ⟨hm,p,hpr,hgt,hsq,hcase⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨below_subset_raw N hm, p, hpr, hgt, hsq,
      hcase.imp_left (cutoff_product hk hn (by omega))⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((sieve_count hK h1 h2).trans ?_)
  have hle : (H:ℝ) ≤ 2*h := by exact_mod_cast (show H ≤ 2*h by unfold H; omega)
  calc
    _ ≤ 9789 * (2*(h:ℝ))^8/K := by gcongr
    _ = 2505984 * (h:ℝ)^8/K := by ring


theorem nth_root_atTop {d : ℕ} (hd : d ≠ 0) : Tendsto (Nat.nthRoot d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^d)] with n hn
  exact (Nat.le_nthRoot_iff hd).mpr hn

theorem tendsto_tail_root (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    Tendsto (fun N => (((below Set.univ N).filter (Tail (K N) N)).card : ℝ) /
      (Nat.nthRoot 12 N:ℝ)^8) atTop (𝓝 0) := by
  let L := fun N => min (K N) (Nat.nthRoot 50 N)
  have hL : Tendsto L atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hK.eventually (eventually_ge_atTop k),
      (nth_root_atTop (by decide : 50 ≠ 0)).eventually (eventually_ge_atTop k)] with n ha hb
    exact le_min ha hb
  have hl : Tendsto (fun N => (L N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hl.const_div_atTop 2505984) (Eventually.of_forall (by intro N; positivity)) ?_
  filter_upwards [hL.eventually (eventually_ge_atTop 3),
    root_atTop.eventually (eventually_ge_atTop 32)] with N hk hh
  have hs : (below Set.univ N).filter (Tail (K N) N) ⊆
      (below Set.univ N).filter (Tail (L N) N) := by
    intro x hx
    obtain ⟨hm,p,hpr,hgt,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,p,hpr,(min_le_left ..).trans_lt hgt,ht⟩
  have hpow : L N ^ 50 ≤ N :=
    (Nat.le_nthRoot_iff (by decide : 50 ≠ 0)).mp (min_le_right ..)
  have hn : 0 < (Nat.nthRoot 12 N:ℝ) := by
    exact_mod_cast (show 0 < Nat.nthRoot 12 N by omega)
  apply (div_le_iff₀ (pow_pos hn 8)).mpr
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((tail_count hk hpow hh).trans ?_)
  exact le_of_eq (by ring)

/-- Arbitrary diverging lower thresholds, including thresholds slower than any power. -/
theorem tendsto_tail (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    Tendsto (fun N => (((below Set.univ N).filter (Tail (K N) N)).card : ℝ) /
      (below Set.univ N).card) atTop (𝓝 0) := by
  have h := (tendsto_tail_root K hK).div tendsto_volume (by norm_num)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [root_atTop.eventually (eventually_ge_atTop 1)] with N hn
  have hpos : (Nat.nthRoot 12 N:ℝ)^8 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  exact div_div_div_cancel_right₀ hpos _ _

def Minor (d N : ℕ) (x : Label) : Prop :=
  ∃ p : ℕ, p.Prime ∧ N < p^d ∧ p^2 ∣ (model x).Δ.natAbs ∧
    (p^50 ≤ N^9 ∨ p ∣ (model x).c₄.natAbs)

theorem minor_iff {d : ℕ} (hd : d ≠ 0) (N : ℕ) (x : Label) :
    Minor d N x ↔ Tail (Nat.nthRoot d N) N x := by
  simp only [Minor, Tail, Nat.nthRoot_lt_iff hd]

theorem tendsto_minor_of_pos (d : ℕ) (hd : d ≠ 0) :
    Tendsto (fun N => (((below Set.univ N).filter (Minor d N)).card : ℝ) /
      (below Set.univ N).card) atTop (𝓝 0) := by
  have h := tendsto_tail (Nat.nthRoot d) (nth_root_atTop hd)
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [show (below Set.univ N).filter (Tail (Nat.nthRoot d N) N) =
    (below Set.univ N).filter (Minor d N) from
      filter_congr fun x _ => (minor_iff hd N x).symm]

theorem tendsto_minor (d : ℕ) (hd : 84 ≤ d) :
    Tendsto (fun N => (((below Set.univ N).filter (Minor d N)).card : ℝ) /
      (below Set.univ N).card) atTop (𝓝 0) :=
  tendsto_minor_of_pos d (by omega)

end TwoMarked.Ordinary
