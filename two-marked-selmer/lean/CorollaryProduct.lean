import CorollaryMass

/-!
# Finite local tests and their limiting product

At a prime p the test may have any exponent, zero included. Restricting
to S imposes precisely the tests for p in S. Coprimality gives the
product of the local densities without reference to the height cutoff.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Corollary
open Coverage Exhaust

structure Tests where
  exponent : ℕ → ℕ
  accepted : (p : ℕ) → Finset (Quad (p ^ exponent p))

namespace Tests
variable (T : Tests)

def allows (p : ℕ) (x : Label) : Prop := red (p ^ T.exponent p) x ∈ T.accepted p

def inside (S : Finset ℕ) : Set Label := {x | ∀ p ∈ S, T.allows p x}

def through (L : ℕ) : Set Label := T.inside (L+1).primesBelow

def family : Set Label := {x | ∀ p : ℕ, p.Prime → T.allows p x}

def localRate (p : ℕ) := if p.Prime then density (T.accepted p) else 1

def partialRate (L : ℕ) := ∏ p ∈ (L+1).primesBelow, density (T.accepted p)

def rate := ∏' p : ℕ, T.localRate p

theorem through_iff {x : Label} {L : ℕ} :
    x ∈ T.through L ↔ ∀ p : ℕ, p.Prime → p ≤ L → T.allows p x := by
  constructor
  · exact fun h p hp hl => h p (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hl,hp⟩)
  · intro h p hp
    obtain ⟨hl,hpr⟩ := Nat.mem_primesBelow.mp hp
    exact h p hpr (Nat.le_of_lt_succ hl)

theorem inside_crt (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    ∃ (m : ℕ) (_ : NeZero m) (U : Finset (Quad m)),
      m = ∏ p ∈ S, p ^ T.exponent p ∧ T.inside S = cut U ∧
      density U = ∏ p ∈ S, density (T.accepted p) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,inferInstance,univ,by simp,?_,?_⟩
    · ext x
      simp [inside,cut]
    · rw [density, card_univ,card_quad]
      norm_num
  | @insert p S hp ih =>
    have hpr := hs p (mem_insert_self ..)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨m,hm,U,hm',hu,hd⟩ := ih hS
    have hc : (p ^ T.exponent p).Coprime m := by
      rw [hm']
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hpr (hS q hq)).mpr
        (by rintro rfl; contradiction)).pow_right _
    have : NeZero p := ⟨hpr.ne_zero⟩
    refine ⟨p ^ T.exponent p * m,inferInstance,combine hc (T.accepted p) U,?_,?_,?_⟩
    · rw [prod_insert hp,hm']
    · ext x
      have hcut : x ∈ cut U ↔ ∀ q ∈ S, T.allows q x := by rw [← hu]; rfl
      change (∀ q ∈ insert p S, T.allows q x) ↔ red (p ^ T.exponent p * m) x ∈ combine hc (T.accepted p) U
      rw [forall_mem_insert, mem_combine, ← hcut]
      have ha : project (p ^ T.exponent p) (red (p ^ T.exponent p * m) x) =
          red (p ^ T.exponent p) x := project_int (Nat.dvd_mul_right _ _) _ _ _ _
      have hb : project m (red (p ^ T.exponent p * m) x) = red m x :=
        project_int (Nat.dvd_mul_left _ _) _ _ _ _
      rw [ha,hb]
      rfl
    · rw [density_combine,prod_insert hp,hd]

theorem through_crt (L : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (U : Finset (Quad m)),
      T.through L = cut U ∧ density U = T.partialRate L := by
  obtain ⟨m,hm,U,_,hu,hd⟩ := T.inside_crt (L+1).primesBelow
    (fun _ hp => (Nat.mem_primesBelow.mp hp).2)
  exact ⟨m,hm,U,hu,hd⟩

theorem local_bound (p : ℕ) : 0 ≤ T.localRate p ∧ T.localRate p ≤ 1 := by
  rw [localRate]
  split
  next hp =>
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ⟨density_nonneg _,density_le_one _⟩
  next => exact ⟨zero_le_one,le_rfl⟩

theorem prod_bound (S : Finset ℕ) :
    0 ≤ ∏ p ∈ S, T.localRate p ∧ ∏ p ∈ S, T.localRate p ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    exact ⟨mul_nonneg (T.local_bound p).1 ih.1,
      (mul_le_of_le_one_left ih.1 (T.local_bound p).2).trans ih.2⟩

theorem deficit (S : Finset ℕ) :
    1 - ∏ p ∈ S, T.localRate p ≤ ∑ p ∈ S, (1 - T.localRate p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp]
    have ha := sub_nonneg.mpr (T.local_bound p).2
    have hb := sub_nonneg.mpr (T.prod_bound S).2
    linarith only [ih,mul_nonneg ha hb]

theorem product_limit : HasProd T.localRate T.rate := by
  let f := fun S : Finset ℕ => ∏ p ∈ S, T.localRate p
  have ha : Antitone f := by
    intro S R h
    unfold f
    rw [← prod_sdiff h]
    exact mul_le_of_le_one_left (T.prod_bound S).1 (T.prod_bound _).2
  have hb : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨S,rfl⟩
    exact (T.prod_bound S).1
  have ht : HasProd T.localRate (⨅ S, f S) := tendsto_atTop_ciInf ha hb
  rw [rate, ht.tprod_eq]
  exact ht

theorem partial_eq (L : ℕ) :
    T.partialRate L = ∏ p ∈ range (L+1), T.localRate p := by
  rw [partialRate,Nat.primesBelow,prod_filter]
  rfl

theorem tendsto_partial : Tendsto T.partialRate atTop (𝓝 T.rate) := by
  have h : Tendsto (fun L : ℕ => L+1) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_succ L) tendsto_id
  exact (T.product_limit.tendsto_prod_nat.comp h).congr' (Eventually.of_forall fun L =>
    (T.partial_eq L).symm)

theorem rate_bound : 0 ≤ T.rate ∧ T.rate ≤ 1 := by
  constructor
  · apply ge_of_tendsto T.tendsto_partial
    exact Eventually.of_forall fun L => (T.partial_eq L).symm ▸ (T.prod_bound (range (L+1))).1
  · apply le_of_tendsto T.tendsto_partial
    exact Eventually.of_forall fun L => (T.partial_eq L).symm ▸ (T.prod_bound (range (L+1))).2

end Tests
end TwoMarked.Corollary
