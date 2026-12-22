import FieldTailRecover

/-!
# Multiplication table bounds from a pair of reduced bases

The parameter μ is the length on the ideal after dividing each
embedding by the square root of the absolute value of δ there.
The field multiplication bound below concerns arbitrary x,y before
the three shears. The factor 9 can be absorbed in the two quotient
lengths. The integral assertions concern only the unsheared lattice.
-/

noncomputable section
open Finset
open scoped Classical
namespace TwoMarked.FieldTail

def side (c d e : ℝ) : Fin 3 → ℝ := ![c,d,e]

variable {K Y : ℝ}

abbrev Shape.length (s : Shape K Y) := side s.c s.d s.e

structure Reduced (r : Frame) (s : Shape K Y) where
  μ : r.F → ℝ
  nonneg : ∀ x, 0 ≤ μ x
  tri : ∀ x y, μ (x+y) ≤ μ x + μ y
  scale : ∀ (n : ℕ) x, μ (n • x) ≤ n * μ x
  lengths : ∀ i, μ (r.b i) ≤ s.length i
  integral : ∀ x ∈ r.lattice, ∀ y ∈ r.lattice, ∃ i j : ℤ, r.p.p (x*y) = ((i:ℚ),(j:ℚ))
  estimate : ∀ x y,
    |((r.p.p (x*y)).1:ℝ)| ≤ μ x * μ y / (9*s.a) ∧
    |((r.p.p (x*y)).2:ℝ)| ≤ μ x * μ y / (9*s.b)

namespace Reduced
variable {r : Frame} {s : Shape K Y} (q : Reduced r s)

theorem moved_bound {u : Shear} (hu : u ∈ s.shifts) (i : Fin 3) :
    q.μ (moved r.b u i) ≤ 3 * s.length i := by
  simp only [Shape.shifts, shears, mem_product, mem_range, Nat.lt_succ_iff] at hu
  have hc := lt_of_lt_of_le zero_lt_one s.hc
  have hd := hc.trans_le s.hcd
  have he := hd.trans_le s.hde
  have bound (i : Fin 3) (n : ℕ) (t : ℝ) (hs : 0 < s.length i) (ht : 0 < t)
      (hn : n ≤ ⌊t / s.length i⌋₊) : q.μ (n • r.b i) ≤ t := by
    have hi := (le_div_iff₀ hs).mp ((Nat.le_floor_iff (by positivity)).mp hn)
    exact (q.scale n _).trans ((mul_le_mul_of_nonneg_left (q.lengths i)
      (Nat.cast_nonneg n)).trans hi)
  have e₀ : q.μ (r.b 0) ≤ s.c := q.lengths 0
  have e₁ : q.μ (r.b 1) ≤ s.d := q.lengths 1
  have e₂ : q.μ (r.b 2) ≤ s.e := q.lengths 2
  fin_cases i
  · change q.μ (r.b 0) ≤ 3*s.c
    linarith
  · change q.μ (r.b 1 + u.1 • r.b 0) ≤ 3*s.d
    refine (q.tri _ _).trans ?_
    linarith [bound 0 u.1 s.d hc hd hu.1]
  · change q.μ (r.b 2 + u.2.1 • r.b 0 + u.2.2 • r.b 1) ≤ 3*s.e
    refine (q.tri _ _).trans ?_
    linarith only [q.tri (r.b 2) (u.2.1 • r.b 0), e₂,
      bound 0 u.2.1 s.e hc he hu.2.1, bound 1 u.2.2 s.e hd he hu.2.2]

private def pack (f : Fin 3 → Fin 3 → ℤ) : Six :=
  (f 0 0,f 0 1,f 0 2,f 1 1,f 1 2,f 2 2)

private theorem pack_mem (a : ℝ) (ha : 0 < a) (f : Fin 3 → Fin 3 → ℤ)
    (h : ∀ i j, |(f i j : ℝ)| ≤ s.length i * s.length j / a) :
    pack f ∈ mat a s.c s.d s.e := by
  have hc := lt_of_lt_of_le zero_lt_one s.hc
  have hd := hc.trans_le s.hcd
  have he := hd.trans_le s.hde
  simp only [pack,mat,mem_product]
  refine ⟨(mem_coeff (by positivity)).mpr ?_, (mem_coeff (by positivity)).mpr ?_,
    (mem_coeff (by positivity)).mpr ?_, (mem_coeff (by positivity)).mpr ?_,
    (mem_coeff (by positivity)).mpr ?_, (mem_coeff (by positivity)).mpr ?_⟩
  · rw [pow_two]; exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · rw [pow_two]; exact h 1 1
  · exact h 1 2
  · rw [pow_two]; exact h 2 2

include q in
theorem in_box {u : Shear} (hu : u ∈ s.shifts) :
    ∃ z ∈ s.forms, r.records u z := by
  have hl (i : Fin 3) : moved r.b u i ∈ r.lattice := by
    rw [Frame.lattice, ← moved_span ℤ r.b u]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose f g eq using fun (i j : Fin 3) => q.integral _ (hl i) _ (hl j)
  have hw (a : ℝ) (ha : 0 < a) (i j : Fin 3) :
      q.μ (moved r.b u i) * q.μ (moved r.b u j) / (9*a) ≤ s.length i * s.length j / a := by
    calc
      _ ≤ (3*s.length i) * (3*s.length j) / (9*a) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (q.moved_bound hu i) (q.moved_bound hu j) (q.nonneg _)
          ((q.nonneg _).trans (q.moved_bound hu i))
      _ = _ := by ring
  refine ⟨(pack f,pack g),mem_product.mpr
    ⟨pack_mem _ s.ha _ ?_,pack_mem _ (s.ha.trans_le s.hab) _ ?_⟩,?_⟩
  · intro i j
    have e := (q.estimate (moved r.b u i) (moved r.b u j)).1.trans (hw _ s.ha i j)
    simpa only [eq, Rat.cast_intCast] using e
  · intro i j
    have e := (q.estimate (moved r.b u i) (moved r.b u j)).2.trans (hw _ (s.ha.trans_le s.hab) i j)
    simpa only [eq, Rat.cast_intCast] using e
  · intro i j
    fin_cases i <;> fin_cases j
    · exact eq 0 0
    · exact eq 0 1
    · exact eq 0 2
    · rw [mul_comm]; exact eq 0 1
    · exact eq 1 1
    · exact eq 1 2
    · rw [mul_comm]; exact eq 0 2
    · rw [mul_comm]; exact eq 1 2
    · exact eq 2 2
end Reduced

/-- Select a separated subfamily covering a finite set. This is used
twice, first for isomorphic fields and then for homothetic ideals. -/
theorem representatives {ι : Type*} (S : Finset ι) (R : ι → ι → Prop)
    (hrefl : ∀ i, R i i) (hsymm : ∀ i j, R i j → R j i) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, R i j → i = j) ∧ (∀ i ∈ S, ∃ j ∈ T, R i j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨T,hT,sep,cov⟩ := ih
    by_cases h : ∃ j ∈ T, R a j
    · exact ⟨T,hT.trans (subset_insert _ _),sep,fun i hi =>
        (mem_insert.mp hi).elim (fun e => e.symm ▸ h) (cov i)⟩
    refine ⟨insert a T, insert_subset_insert a hT, ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hiT <;> rcases mem_insert.mp hj with rfl|hjT
      · rfl
      · exact (h ⟨j,hjT,hij⟩).elim
      · exact (h ⟨i,hiT,hsymm _ _ hij⟩).elim
      · exact sep _ hiT _ hjT hij
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨_,mem_insert_self ..,hrefl _⟩
      obtain ⟨j,hj,hij⟩ := cov _ hi
      exact ⟨j,mem_insert_of_mem hj,hij⟩

end TwoMarked.FieldTail
