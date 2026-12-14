import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Two reindexings of absolutely convergent series

First split a positive integer uniquely as a squarefree part times a square.
Then split a squarefree integer into its common divisor with a fixed positive
integer and a factor coprime to that integer. Reindex the support before
forming iterated sums, so that summability is preserved in both directions.
-/

noncomputable section
namespace PrimeTwists.Moment

variable {A : Type*} [NormedAddCommGroup A] {a : A} {f : ℕ → A}

/-- An explicit parametrization on the nonzero terms suffices.
The domain predicate can include extra terms of value zero. -/
private theorem hasSum_reindexed {ι κ : Type*} {u : ι → A} {v : κ → A}
    (e : κ → ι) (p : κ → Prop)
    (hv : ∀ x, v x ≠ 0 → p x)
    (hi : Set.InjOn e {x | p x})
    (hu : ∀ i, u i ≠ 0 → ∃ x, p x ∧ e x = i)
    (he : ∀ x, p x → u (e x) = v x) :
    HasSum u a ↔ HasSum v a := by
  refine hasSum_iff_hasSum_of_ne_zero_bij (fun x => e x.val) ?_ ?_ ?_
  · intro x y h
    exact Subtype.ext (hi (hv _ x.property) (hv _ y.property) h)
  · intro i h
    obtain ⟨x, hx, rfl⟩ := hu i h
    exact ⟨⟨x, (he x hx).symm.trans_ne h⟩, rfl⟩
  · exact fun x => he x.val (hv _ x.property)

/-- The squarefree part and the nonnegative square root of the complementary
factor are both determined, away from zero. -/
theorem squarefree_decomposition_unique {r k s l : ℕ}
    (hr : r ≠ 0) (hk : Squarefree k) (hl : Squarefree l)
    (h : k * r ^ 2 = l * s ^ 2) : (r, k) = (s, l) := by
  have hkl : k = l := by
    have he : r ^ 2 * k = s ^ 2 * l := by rwa [mul_comm, mul_comm _ l]
    have he' : (r : ℚ) ^ 2 * ((k : ℤ) : ℚ) = (s : ℚ) ^ 2 * ((l : ℤ) : ℚ) := by
      exact_mod_cast he
    exact_mod_cast Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr hk)
      (Int.squarefree_natCast.mpr hl) r s (by exact_mod_cast hr) he'
  subst l
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk.ne_zero) h
  exact Prod.ext (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) he) rfl

theorem hasSum_squarefree_iff (h0 : f 0 = 0) :
    HasSum f a ↔ HasSum (fun x : ℕ × ℕ =>
      if Squarefree x.2 then f (x.2 * x.1 ^ 2) else 0) a := by
  refine hasSum_reindexed (fun x => x.2 * x.1 ^ 2)
    (fun x => x.1 ≠ 0 ∧ Squarefree x.2) ?_ ?_ ?_ ?_
  · rintro ⟨r,k⟩ hx
    change (if Squarefree k then f (k * r ^ 2) else 0) ≠ 0 at hx
    split at hx
    · exact ⟨fun (hr : r = 0) => hx (by simp [hr, h0]), by assumption⟩
    · contradiction
  · rintro ⟨r,k⟩ ⟨hr,hk⟩ ⟨s,l⟩ ⟨_,hl⟩ he
    exact squarefree_decomposition_unique hr hk hl he
  · intro i hi
    obtain ⟨r,k,he,hk⟩ := exists_sq_mul_squarefree i
    have hr : r ≠ 0 := by
      rintro rfl
      exact hi (by rw [← he]; simp [h0])
    exact ⟨(r,k), ⟨hr,hk⟩, (mul_comm _ _).trans he⟩
  · exact fun _ hx => (ite_eq_left hx.2).symm

theorem hasSum_squarefree (h0 : f 0 = 0) (h : HasSum f a) :
    HasSum (fun x : ℕ × ℕ => if Squarefree x.2 then f (x.2 * x.1 ^ 2) else 0) a :=
  (hasSum_squarefree_iff h0).mp h

theorem summable_squarefree_iff (h0 : f 0 = 0) :
    Summable f ↔ Summable (fun x : ℕ × ℕ =>
      if Squarefree x.2 then f (x.2 * x.1 ^ 2) else 0) :=
  exists_congr fun _ => hasSum_squarefree_iff h0

theorem summable_squarefree (h0 : f 0 = 0) (h : Summable f) :
    Summable (fun x : ℕ × ℕ => if Squarefree x.2 then f (x.2 * x.1 ^ 2) else 0) :=
  (summable_squarefree_iff h0).mp h

section
variable [CompleteSpace A]

theorem hasSum_squarefree_iterated (h0 : f 0 = 0) (h : HasSum f a) :
    HasSum (fun r : ℕ => ∑' k : ℕ, if Squarefree k then f (k * r ^ 2) else 0) a := by
  have hs := hasSum_squarefree h0 h
  exact hs.prod_fiberwise fun r => (hs.summable.prod_factor r).hasSum

theorem sum_squarefree (h0 : f 0 = 0) (h : Summable f) :
    (∑' n, f n) = ∑' r : ℕ, ∑' k : ℕ, if Squarefree k then f (k * r ^ 2) else 0 :=
  (hasSum_squarefree_iterated h0 h.hasSum).tsum_eq.symm

end

variable {r : ℕ}

/-- For a squarefree input, the quotient by the common divisor is already
coprime to the entire modulus, including its repeated prime factors. -/
theorem squarefree_gcd_split {k : ℕ} (hr : 0 < r) (hk : Squarefree k) :
    Squarefree (k.gcd r) ∧ Squarefree (k / k.gcd r) ∧ (k / k.gcd r).Coprime r := by
  have hprod : Squarefree (k.gcd r * (k / k.gcd r)) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left k r)]
  obtain ⟨hcop, hg, hl⟩ := Nat.squarefree_mul_iff.mp hprod
  refine ⟨hg, hl, ?_⟩
  have hs := Nat.coprime_mul_iff_right.mpr
    ⟨hcop.symm, Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k hr)⟩
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right k r)] at hs

theorem hasSum_squarefree_coprime_iff (hr : 0 < r) :
    HasSum (fun k => if Squarefree k then f k else 0) a ↔
    HasSum (fun x : ℕ × ℕ =>
      if x.1 ∈ r.divisors ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ x.2.Coprime r
      then f (x.1 * x.2) else 0) a := by
  let p (x : ℕ × ℕ) :=
    x.1 ∈ r.divisors ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ x.2.Coprime r
  have hleft (x : ℕ × ℕ) (hx : p x) : (x.1 * x.2).gcd r = x.1 :=
    (hx.2.2.2.gcd_mul_right_cancel _).trans (Nat.gcd_eq_left (Nat.mem_divisors.mp hx.1).1)
  refine hasSum_reindexed (fun x => x.1 * x.2) p ?_ ?_ ?_ ?_
  · intro x hx
    split at hx
    · assumption
    · contradiction
  · intro x hx y hy he
    have hxy : x.1 = y.1 := (hleft x hx).symm.trans
      ((congrArg (fun n : ℕ => n.gcd r) he).trans (hleft y hy))
    refine Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx.2.1.ne_zero) ?_)
    exact he.trans (by rw [hxy])
  · intro k hk
    have hs : Squarefree k := by
      split at hk
      · assumption
      · contradiction
    exact ⟨(k.gcd r, k / k.gcd r),
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k r, hr.ne'⟩, squarefree_gcd_split hr hs⟩,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left k r)⟩
  · intro x hx
    have hg : x.1 ∣ r := (Nat.mem_divisors.mp hx.1).1
    have hs : Squarefree (x.1 * x.2) :=
      (Nat.squarefree_mul (hx.2.2.2.of_dvd_right hg).symm).mpr ⟨hx.2.1, hx.2.2.1⟩
    exact (ite_eq_left hs).trans (ite_eq_left hx).symm

theorem hasSum_squarefree_coprime (hr : 0 < r)
    (h : HasSum (fun k => if Squarefree k then f k else 0) a) :
    HasSum (fun x : ℕ × ℕ =>
      if x.1 ∈ r.divisors ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ x.2.Coprime r
      then f (x.1 * x.2) else 0) a :=
  (hasSum_squarefree_coprime_iff hr).mp h

theorem summable_squarefree_coprime_iff (hr : 0 < r) :
    Summable (fun k => if Squarefree k then f k else 0) ↔
    Summable (fun x : ℕ × ℕ =>
      if x.1 ∈ r.divisors ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ x.2.Coprime r
      then f (x.1 * x.2) else 0) :=
  exists_congr fun _ => hasSum_squarefree_coprime_iff hr

theorem summable_squarefree_coprime (hr : 0 < r)
    (h : Summable fun k => if Squarefree k then f k else 0) :
    Summable (fun x : ℕ × ℕ =>
      if x.1 ∈ r.divisors ∧ Squarefree x.1 ∧ Squarefree x.2 ∧ x.2.Coprime r
      then f (x.1 * x.2) else 0) :=
  (summable_squarefree_coprime_iff hr).mp h

variable [CompleteSpace A]

theorem hasSum_squarefree_coprime_iterated (hr : 0 < r)
    (h : HasSum (fun k => if Squarefree k then f k else 0) a) :
    HasSum (fun g => if g ∈ r.divisors ∧ Squarefree g then
      ∑' l, if Squarefree l ∧ Nat.Coprime l r then f (g * l) else 0
      else 0) a := by
  have hs := hasSum_squarefree_coprime hr h
  refine hs.prod_fiberwise fun g => ?_
  have hp := (hs.summable.prod_factor g).hasSum
  by_cases hg : g ∈ r.divisors
  · by_cases hsg : Squarefree g
    · simpa [hg, hsg] using hp
    · simp [hg, hsg]
  · simp [hg]

theorem sum_squarefree_coprime (hr : 0 < r)
    (h : Summable fun k => if Squarefree k then f k else 0) :
    (∑' k, if Squarefree k then f k else 0) =
      ∑ g ∈ r.divisors, if Squarefree g then
        (∑' l, if Squarefree l ∧ Nat.Coprime l r then f (g * l) else 0) else 0 := by
  have hs := hasSum_squarefree_coprime_iterated hr h.hasSum
  rw [← hs.tsum_eq, tsum_eq_sum (s := r.divisors)]
  · exact Finset.sum_congr rfl fun g hg => by simp [hg]
  · exact fun g hg => by simp [hg]

#print axioms sum_squarefree
#print axioms sum_squarefree_coprime

end PrimeTwists.Moment
