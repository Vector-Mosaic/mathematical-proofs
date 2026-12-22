import Tangent

/-!
# A prime test used on labels and on representatives

Count independent residue tests in any dimension. The same convergence
proof handles the exact fraction of labels used in the tangent test and
any positive constant times that fraction for vectors.
-/
noncomputable section
open Filter Topology Finset
open scoped Classical

namespace PrimeTests

section CRT
variable {ι : Type*} [Fintype ι] (m : ι → ℕ) (d : ℕ)

def reduce (x : Fin d → ZMod (∏ i, m i)) (i : ι) (j : Fin d) : ZMod (m i) :=
  ZMod.castHom (dvd_prod_of_mem m (mem_univ i)) _ (x j)

/-- Simultaneous local tests on d entries count independently. -/
theorem simultaneous (cop : Pairwise (Function.onFun Nat.Coprime m))
    (U : (i : ι) → Set (Fin d → ZMod (m i))) :
    Nat.card {x : Fin d → ZMod (∏ i, m i) // ∀ i, reduce m d x i ∈ U i} =
    ∏ i, Nat.card (U i) := by
  let e := ((Equiv.refl (Fin d)).arrowCongr (ZMod.prodEquivPi m cop).toEquiv).trans
    (Equiv.piComm (fun (_ : Fin d) i => ZMod (m i)))
  have he (x : Fin d → ZMod (∏ i, m i)) (i : ι) : e x i = reduce m d x i := by
    funext j
    exact ZMod.prodEquivPi_apply m cop (x j) i
  let e' := e.subtypeEquiv
    (p := fun x => ∀ i, reduce m d x i ∈ U i)
    (q := fun y => ∀ i, y i ∈ U i)
    (by intro x; simp only [he])
  rw [Nat.card_congr (e'.trans Equiv.subtypePiEquivPi), Nat.card_pi]

end CRT

/-- Fraction missing all tests at primes strictly between L and n. -/
def missed (L : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ range n with p.Prime ∧ L < p, (1 - w p)

/-- A lower bound c/p for the fraction excluded at each large prime
forces the product of miss rates to vanish. -/
theorem vanishes (L : ℕ) (w : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hw : ∀ p : ℕ, p.Prime → L < p → c / p ≤ w p ∧ w p ≤ 1) :
    Tendsto (missed L w) atTop (𝓝 0) := by
  let f (p : ℕ) := if p.Prime ∧ L < p then w p else 0
  have bounds (p : ℕ) : 0 ≤ f p ∧ f p ≤ 1 := by
    unfold f
    split
    · next h => exact ⟨(by positivity : 0 ≤ c / (p : ℝ)).trans (hw p h.1 h.2).1,
        (hw p h.1 h.2).2⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have diverges : ¬ Summable f := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_nat_add_iff (L+1)).mp
    refine ((summable_nat_add_iff (L+1)).mpr (h.div_const c)).of_nonneg_of_le
      (fun i => Set.indicator_nonneg (fun p _ => by positivity) _) ?_
    intro i
    set p := i+(L+1)
    have hL : L < p := by omega
    by_cases hp : p.Prime
    · rw [Set.indicator_of_mem (show p ∈ {n : ℕ | n.Prime} from hp)]
      simp only [f, hp, hL, and_self, ite_true]
      rw [le_div_iff₀ hc, div_mul_eq_mul_div, one_mul]
      exact (hw p hp hL).1
    · rw [Set.indicator_of_notMem (show p ∉ {n : ℕ | n.Prime} from hp)]
      exact div_nonneg (bounds p).1 hc.le
  have lim : Tendsto (fun n => ∑ i ∈ range n, f i) atTop atTop :=
    not_not.mp ((summable_iff_not_tendsto_nat_atTop_of_nonneg
      fun i => (bounds i).1).not.mp diverges)
  have prod (n : ℕ) : missed L w n = ∏ i ∈ range n, (1 - f i) := by
    rw [missed,prod_filter]
    exact prod_congr rfl fun i _ => by simp [f,sub_ite]
  refine squeeze_zero (fun n => by
    rw [prod]; exact prod_nonneg fun i _ => sub_nonneg.mpr (bounds i).2)
    ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp lim)
  intro n
  change missed L w n ≤ Real.exp (-(∑ i ∈ range n, f i))
  rw [prod, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (bounds i).2) fun i _ => ?_
  simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-f i)

/-- The proportion of the p⁴ labels in the tangent test at p > 3. -/
def share (p : ℕ) : ℝ := (p - 1 : ℝ)^3 / (2 * p^4 : ℝ)

/-- The fraction used here is the actual relative count for the test. -/
theorem tangent_share (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hc : ringChar K ≠ 2) (h₃ : (3:K) ≠ 0) :
    (Tangent.labels K).card / (Fintype.card (K × K × K × K) : ℝ) =
    share (Fintype.card K) := by
  have cnt := Tangent.twice_labels_card K hc h₃
  have cnt' := congrArg (Nat.cast : ℕ → ℝ) cnt
  push_cast [Nat.cast_sub (Fintype.card_pos (α := K))] at cnt'
  simp only [share, Fintype.card_prod, Nat.cast_mul, ← cnt']
  ring

theorem share_bounds (p : ℕ) (hp : p.Prime) :
    (1/16 : ℝ) / p ≤ share p ∧ share p ≤ 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 0 ≤ (p : ℝ) - 1 := by linarith
  unfold share
  constructor
  · have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (p : ℝ)/2)
      (by linarith : (p : ℝ)/2 ≤ p-1) 3
    field_simp
    linarith
  · have h₂ := pow_le_pow_left₀ hx (by linarith : (p : ℝ)-1 ≤ p) 3
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (p:ℝ)^3 by positivity) hx]

theorem labels (L : ℕ) : Tendsto (missed L share) atTop (𝓝 0) :=
  vanishes _ _ (by norm_num : (0:ℝ) < 1/16) fun p hp _ => share_bounds p hp

theorem vectors (L : ℕ) (w : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hw : ∀ p : ℕ, p.Prime → L < p → b * share p ≤ w p ∧ w p ≤ 1) :
    Tendsto (missed L w) atTop (𝓝 0) := by
  refine vanishes L w (c := b * (1/16)) (by positivity) fun p hp hl => ⟨?_,(hw p hp hl).2⟩
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (share_bounds p hp).1 hb.le).trans (hw p hp hl).1

end PrimeTests

#print axioms PrimeTests.simultaneous
#print axioms PrimeTests.tangent_share
#print axioms PrimeTests.labels
#print axioms PrimeTests.vectors
