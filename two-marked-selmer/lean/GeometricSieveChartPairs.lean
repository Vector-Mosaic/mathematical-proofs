import GeometricSieveCharts

/-!
# Prime incidences in finitely many charts

The chart sieve counts each integer point once. When each incidence
also forces divisibility of at least one of a fixed number of nonzero
values of polynomial growth, we can count all pairs with a prime.
-/

noncomputable section
open Finset
open scoped Classical

namespace TwoMarked.GeometricSieve

variable {d k : ℕ} {J I : Type*} [Fintype J] [Fintype I]

theorem chart_union (F : J → Fin (d+k) → MvPolynomial (Fin d) ℤ)
    (q : J → MvPolynomial (Fin d) ℤ) (hq : ∀ j, q j ≠ 0) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, 0 < U →
      ∀ s : Finset (Fin (d+k) → ℤ), (∀ x ∈ s, (∀ l, (x l).natAbs ≤ U) ∧
        ∃ p : ℕ, p.Prime ∧ U < p ∧ ∃ j, onChart (F j) (q j) x p) →
      (s.card:ℝ) ≤ C * (U:ℝ)^(d+1) := by
  choose C hC hb using fun j => chart_sieve (F j) (q j) (hq j) hk
  have hc : 0 ≤ ∑ j, C j := sum_nonneg fun j _ => (hC j).le
  refine ⟨(∑ j, C j)*2 + 1, by positivity, ?_⟩
  intro U hU s hs
  let t := fun j => s.filter fun x => ∃ p : ℕ, p.Prime ∧ U < p ∧ onChart (F j) (q j) x p
  have ht (j : J) : ((t j).card:ℝ) ≤ C j * (2*(U:ℝ)^(d+1)) := by
    have he : (U:ℝ)^(d+k) / (U:ℝ)^(k-1) = (U:ℝ)^(d+1) := by
      apply (div_eq_iff (by positivity : (U:ℝ)^(k-1) ≠ 0)).mpr
      rw [← pow_add, show d+1+(k-1)=d+k from by omega]
    rw [two_mul]
    have h := hb j U U hU hU (t j) (by
      intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      exact ⟨(hs x hx).1, hp⟩)
    rwa [he] at h
  have hu : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨p,hp,hu,j,hj⟩ := (hs x hx).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hx,p,hp,hu,hj⟩⟩
  calc
    (s.card:ℝ) ≤ ↑(∑ j, (t j).card) := by
      exact_mod_cast (card_le_card hu).trans card_biUnion_le
    _ = ∑ j, ((t j).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ j, C j * (2*(U:ℝ)^(d+1)) := sum_le_sum fun j _ => ht j
    _ ≤ _ := by rw [← sum_mul, ← mul_assoc]; gcongr; linarith

private theorem test_bound {U H L : ℕ} (hU : 2 ≤ U) (t : I → ℤ) :
    (univ.biUnion fun i =>
      largeDivisors U (min (t i).natAbs (H*U^L))).card ≤ Fintype.card I * (H+L) := by
  rw [← card_univ]
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro i _
  apply largeDivisors_bound hU
  refine (min_le_right _ _).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n:=H)).le.trans
    (Nat.pow_le_pow_left hU _))

/-- A chart and a nonzero divisible test may be chosen separately for
    each pair. The family, the tests and the integer encoding stay fixed
    on the box. The constant is uniform in the tests themselves. -/
theorem chart_pairs (F : J → Fin (d+k) → MvPolynomial (Fin d) ℤ)
    (q : J → MvPolynomial (Fin d) ℤ) (hq : ∀ j, q j ≠ 0) (hk : 2 ≤ k)
    (I : Type*) [Fintype I] (H L : ℕ) {A : Type*} (v : A → Fin (d+k) → ℤ)
    (hv : Function.Injective v) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, 2 ≤ U →
      ∀ (tests : A → I → ℤ) (s : Finset (A × ℕ)),
      (∀ a ∈ s, (∀ l, (v a.1 l).natAbs ≤ U) ∧ a.2.Prime ∧ U < a.2 ∧
        (∃ j, onChart (F j) (q j) (v a.1) a.2) ∧
        ∃ i, tests a.1 i ≠ 0 ∧ (tests a.1 i).natAbs ≤ H*U^L ∧ (a.2:ℤ) ∣ tests a.1 i) →
      (s.card:ℝ) ≤ C * (U:ℝ)^(d+1) := by
  obtain ⟨C,hC,hb⟩ := chart_union F q hq hk
  let K := Fintype.card I * (H+L)
  refine ⟨((K:ℝ)+1)*C, by positivity, ?_⟩
  intro U hU tests s hs
  let t := s.image Prod.fst
  have ht : (t.card:ℝ) ≤ C*(U:ℝ)^(d+1) := by
    rw [← card_image_of_injective t hv]
    apply hb U (by omega)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hp,hu,hj,_⟩ := hs a ha
    exact ⟨hn,a.2,hp,hu,hj⟩
  have hs' : s.card ≤ K*t.card := by
    refine card_le_mul_card_image_of_maps_to (f:=Prod.fst)
      (fun _ ha => mem_image_of_mem _ ha) K ?_
    intro x _
    apply le_trans _ (test_bound (H:=H) (L:=L) hU (tests x))
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨hsa,rfl⟩ := mem_filter.mp ha
      obtain ⟨_,hp,hu,_,i,hn,hl,hd⟩ := hs a hsa
      apply mem_biUnion.mpr
      refine ⟨i, mem_univ _, ?_⟩
      rw [min_eq_left hl]
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,Int.natCast_dvd.mp hd,Int.natAbs_ne_zero.mpr hn⟩,hu⟩
    intro a ha b hb' he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm) he
  rw [mul_assoc]
  have h : (s.card:ℝ) ≤ (K:ℝ)*t.card := by exact_mod_cast hs'
  exact h.trans (mul_le_mul (by linarith) ht (by positivity) (by positivity))

/-- The same result for the sum over primes in a finite set. The box
    radius is real and only the test singled out for a pair needs to
    satisfy the indicated growth bound. -/
theorem chart_sum (F : J → Fin (d+k) → MvPolynomial (Fin d) ℤ)
    (q : J → MvPolynomial (Fin d) ℤ) (hq : ∀ j, q j ≠ 0) (hk : 2 ≤ k)
    (I : Type*) [Fintype I] (H L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      ∀ (tests : (Fin (d+k) → ℤ) → I → ℤ) (P : Finset ℕ)
        (s : ℕ → Finset (Fin (d+k) → ℤ)),
      (∀ p ∈ P, p.Prime ∧ r < p) →
      (∀ p ∈ P, ∀ x ∈ s p, (∀ l, |(x l : ℝ)| ≤ r) ∧
        (∃ j, onChart (F j) (q j) x p) ∧
        ∃ i, (p:ℤ) ∣ tests x i ∧ tests x i ≠ 0 ∧ |(tests x i : ℝ)| ≤ H*r^L) →
      (∑ p ∈ P, ((s p).card:ℝ)) ≤ C * r^(d+1) := by
  obtain ⟨C,hC,hb⟩ := chart_pairs F q hq hk I (H*2^L) L id Function.injective_id
  refine ⟨C,hC,?_⟩
  intro r hr tests P s hP hs
  let U := ⌊r⌋₊
  have hr' : 0 ≤ r := by linarith
  have hU : 2 ≤ U := Nat.le_floor (by simpa using hr)
  have hU' : r ≤ 2*(U:ℝ) := by
    have hu : 2 ≤ (U:ℝ) := by exact_mod_cast hU
    have h : r < U+1 := Nat.lt_floor_add_one r
    linarith
  let g := fun a : Σ _ : ℕ, (Fin (d+k) → ℤ) => (a.2,a.1)
  have hg : Function.Injective g := by
    rintro ⟨p,x⟩ ⟨q,y⟩ he
    simp only [g, Prod.mk.injEq] at he
    rw [he.1, he.2]
  rw [← Nat.cast_sum, ← card_sigma, ← card_image_of_injective _ hg]
  refine (hb U hU tests _ ?_).trans ?_
  · intro a ha
    obtain ⟨⟨p,x⟩,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hp,hx⟩ := mem_sigma.mp hx
    obtain ⟨hsize,hj,i,hd,hn,ht⟩ := hs p hp x hx
    refine ⟨?_,(hP p hp).1,(Nat.floor_lt hr').mpr (hP p hp).2,hj,i,hn,?_,hd⟩
    · intro l
      apply Nat.le_floor
      change ((x l).natAbs:ℝ) ≤ r
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact hsize l
    · change (tests x i).natAbs ≤ H*2^L*U^L
      have h : ((tests x i).natAbs:ℝ) ≤ ((H*2^L*U^L:ℕ):ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        push_cast
        rw [mul_assoc, ← mul_pow]
        exact ht.trans (by gcongr)
      exact_mod_cast h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le hr') _) hC.le

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.chart_pairs
#print axioms TwoMarked.GeometricSieve.chart_sum
