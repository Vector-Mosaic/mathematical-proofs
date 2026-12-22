import GeometricSieve

/-!
# Geometric sieve with a finite projection

For a fixed projection with k dependent coordinates and side length W, the
bound per base point is (2DW)^k / M^(k-1) + D^k (1+kWL).  The first term
sums the congruences up to W. The second charges the exceptional pairs above
W once per witnessing polynomial and nonzero value. Here D bounds degrees,
W^L bounds the absolute sizes of the evaluations, and M is the lower cutoff.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {M W p k L D : ℕ}

/-- The saving from codimension at least two can be proved by a finite
    telescoping sum. No asymptotic statement about primes is needed. -/
lemma inversePowerTail (W : ℕ) (hM : 0 < M) (hk : 2 ≤ k) :
    ∑ j ∈ Ico M W, (1 / ((j:ℝ)+1))^k ≤ (1 / (M:ℝ))^(k-1) := by
  by_cases hMW : M ≤ W
  · have ht : ∑ j ∈ Ico M W, (1 / (j:ℝ) - 1 / ((j:ℝ)+1)) = 1 / (M:ℝ) - 1 / (W:ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, neg_sub_neg] using sum_Ico_sub (fun j => -(1 / (j:ℝ))) hMW
    have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
    have hkeq : k = n + 2 := by omega
    have hk1 : k - 1 = n + 1 := by omega
    calc
      _ ≤ ∑ j ∈ Ico M W, (1 / (M:ℝ))^n * (1 / (j:ℝ) - 1 / ((j:ℝ)+1)) := by
        apply sum_le_sum
        intro j hj
        have hMj : (M:ℝ) ≤ (j:ℝ) := by exact_mod_cast (mem_Ico.mp hj).1
        have hj' : 0 < (j:ℝ) := hM'.trans_le hMj
        rw [hkeq, pow_add]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity)
          (one_div_le_one_div_of_le hM' (by linarith)) n) ?_ (by positivity) (by positivity)
        field_simp
        nlinarith
      _ = (1 / (M:ℝ))^n * (1 / (M:ℝ) - 1 / (W:ℝ)) := by rw [← mul_sum, ht]
      _ ≤ _ := by
        rw [hk1, pow_succ]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  · rw [Ico_eq_empty_of_le (by omega : W ≤ M), sum_empty]
    positivity

def smallBox (W M : ℕ) (a : ℤ) (f : Fin k → ℤ[X]) : Finset (Fin k → ℕ) :=
  ((Ico M W).filter fun j => (j+1).Prime).biUnion fun j => residueBox W a f (j+1)

lemma smallBox_bound (a : ℤ) (f : Fin k → ℤ[X]) (hM : 0 < M) (hk : 2 ≤ k)
    (hm : ∀ i, (f i).Monic) (hd : ∀ i, (f i).natDegree ≤ D) :
    ((smallBox W M a f).card:ℝ) ≤ (2 * D * W : ℝ)^k / (M:ℝ)^(k-1) := by
  let J := (Ico M W).filter fun j => (j+1).Prime
  have hJ : J ⊆ Ico M W := filter_subset _ _
  have hsmall : (smallBox W M a f).card ≤ ∑ j ∈ J, (residueBox W a f (j+1)).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr hsmall).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ J, (2 * D * W : ℝ)^k * (1 / ((j:ℝ)+1))^k := by
      apply sum_le_sum
      intro j hj
      have hp := (mem_filter.mp hj).2
      have hle : j+1 ≤ W := (mem_Ico.mp (hJ hj)).2
      have hdiv : ((W / (j+1) + 1 : ℕ) : ℝ) ≤ (2 * W:ℝ) / ((j:ℝ)+1) := by
        rw [le_div_iff₀ (by positivity)]
        have h : (W / (j+1) + 1) * (j+1) ≤ 2 * W := by
          rw [Nat.mul_comm, mul_add, mul_one]
          have h' := Nat.mul_div_le W (j+1)
          omega
        exact_mod_cast h
      refine (Nat.cast_le.mpr (residueBox_bound (W:=W) a f hm hd hp)).trans ?_
      rw [Nat.cast_pow, Nat.cast_mul, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      refine (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg D)).trans_eq ?_
      ring
    _ ≤ ∑ j ∈ Ico M W, (2 * D * W : ℝ)^k * (1 / ((j:ℝ)+1))^k :=
      sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (inversePowerTail W hM hk)
        (show (0:ℝ) ≤ (2 * D * W : ℝ)^k by positivity)).trans_eq
      rw [div_pow, one_pow, mul_one_div]

def largeBox (W : ℕ) (a : ℤ) (f : Fin k → ℤ[X]) : Finset (Fin k → ℕ) :=
  exactBox W a f ∪ (nonexact W a f).image Prod.fst

lemma largeBox_bound (a : ℤ) (f : Fin k → ℤ[X]) (hW : 2 ≤ W)
    (hm : ∀ i, (f i).Monic) (hd : ∀ i, (f i).natDegree ≤ D)
    (hsize : ∀ i, ∀ z ∈ range W, ((f i).eval (a+z)).natAbs ≤ W^L) :
    (largeBox W a f).card ≤ D^k * (1 + k * W * L) := by
  unfold largeBox
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add (exactBox_bound a f hm hd)
    (card_image_le.trans (nonexact_bound a f hW hm hd hsize))).trans_eq ?_
  ring

lemma residue_cover {a : ℤ} {f : Fin k → ℤ[X]} {z : Fin k → ℕ}
    (hz : ∀ i, z i < W) (hp : p.Prime) (hpM : M < p)
    (hdiv : ∀ i, p ∣ ((f i).eval (a+z i)).natAbs) :
    z ∈ smallBox W M a f ∪ largeBox W a f := by
  rcases le_or_gt p W with hpW | hpW
  · apply mem_union_left
    have heq : p - 1 + 1 = p := by omega
    refine mem_biUnion.mpr ⟨p - 1, mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rwa [heq]
    rw [heq]
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_range.mpr (hz i), hdiv i⟩
  apply mem_union_right
  by_cases he : ∃ i, (f i).eval (a+z i) ≠ 0
  · exact mem_union_right _ (mem_image.mpr ⟨(z,p), mem_nonexact hz hp hpW hdiv he, rfl⟩)
  · push Not at he
    exact mem_union_left _ (Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_range.mpr (hz i), he i⟩)

/-- The projected geometric sieve.  The image of each point consists of a
    base and translated offsets. The witness prime may depend on the point
    and need not be bounded. -/
theorem geometricSieve {ι α : Type*}
    (Y : Finset ι) (a : ℤ) (f : ι → Fin k → ℤ[X]) (s : Finset α)
    (b : α → ι) (z : α → Fin k → ℕ)
    (hM : 0 < M) (hW : 2 ≤ W) (hk : 2 ≤ k)
    (hm : ∀ y ∈ Y, ∀ i, (f y i).Monic)
    (hd : ∀ y ∈ Y, ∀ i, (f y i).natDegree ≤ D)
    (hsize : ∀ y ∈ Y, ∀ i, ∀ v ∈ range W, ((f y i).eval (a+v)).natAbs ≤ W^L)
    (hinj : Set.InjOn (fun x => (b x,z x)) ↑s)
    (hs : ∀ x ∈ s, b x ∈ Y ∧ (∀ i, z x i < W) ∧
      ∃ p : ℕ, p.Prime ∧ M < p ∧ ∀ i, p ∣ ((f (b x) i).eval (a + z x i)).natAbs) :
    (s.card:ℝ) ≤ Y.card * ((2 * D * W : ℝ)^k / (M:ℝ)^(k-1) +
      (D:ℝ)^k * (1 + k * (W:ℝ) * L)) := by
  rw [card_eq_sum_card_fiberwise (t:=Y) (f:=b) (fun x hx => (hs x hx).1), Nat.cast_sum]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  let G := smallBox W M a (f y)
  let E := largeBox W a (f y)
  have h : (s.filter (fun x => b x = y)).card ≤ (G ∪ E).card := by
    apply card_le_card_of_injOn z
    · intro x hx
      obtain ⟨hx,hxy⟩ := mem_filter.mp hx
      obtain ⟨_,hz,p,hp,hpM,hdiv⟩ := hs x hx
      rw [hxy] at hdiv
      exact residue_cover hz hp hpM hdiv
    · intro x hx v hv he
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      exact hinj hx hv (Prod.ext (hx'.trans hv'.symm) he)
  refine (Nat.cast_le.mpr (h.trans (card_union_le G E))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (smallBox_bound a (f y) hM hk (hm y hy) (hd y hy)) ?_
  exact_mod_cast largeBox_bound (W:=W) a (f y) hW (hm y hy) (hd y hy) (hsize y hy)
end TwoMarked.GeometricSieve
