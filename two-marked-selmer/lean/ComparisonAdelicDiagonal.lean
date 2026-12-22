import ComparisonAdelic

/-! Slowly expanding real windows on the diagonal tensor lattice.

Every fixed residue class converges along a single sequence of cutoffs.
Representative weights may redistribute between truncations, as happens
with reciprocals of the number of representatives in a real window.
No absolute difference estimate between these distributions is needed. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor

attribute [local instance] Place.top Place.meas Place.single Place.prob

/-- For a countable sequence of finite experiments, each converging
    separately for each fixed cutoff, use a single growing cutoff. It
    may be constrained by any given upper envelope tending to infinity. -/
theorem chooseDiagonal {T : ℕ → Type} [∀ n, Finite (T n)]
    (X : ∀ n, T n → ℕ → ℕ → ℝ) (A : ∀ n, T n → ℕ → ℝ)
    (hx : ∀ n i j, Tendsto (X n i j) atTop (𝓝 (A n i j)))
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ N, k N ≤ u N) ∧
      (Monotone u → Monotone k) ∧ ∀ n i,
      Tendsto (fun N => X n i (k N) N - A n i (k N)) atTop (𝓝 0) := by
  let ε (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have good (j : ℕ) : ∀ᶠ N in atTop, ∀ n ∈ Finset.range j, ∀ i,
      dist (X n i j N) (A n i j) < ε j := by
    refine (Finset.eventually_all _).mpr fun n _ => eventually_all.mpr fun i => ?_
    exact Metric.tendsto_nhds.mp (hx n i j) _ (by unfold ε; positivity)
  choose K hK using fun j => eventually_atTop.mp (good j)
  let k (N : ℕ) := Nat.findGreatest (fun j => K j ≤ N) (u N)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop j), eventually_ge_atTop (K j)]
      with N hN hKj
    exact Nat.le_findGreatest hN hKj
  refine ⟨k,hk,fun N => Nat.findGreatest_le _,?_,?_⟩
  · intro hu' n m hnm
    exact Nat.findGreatest_mono (fun _ h => h.trans hnm) (hu' hnm)
  intro n i
  refine squeeze_zero_norm' ?_ (hε.comp hk)
  filter_upwards [hk.eventually (eventually_gt_atTop n), eventually_ge_atTop (K 0)]
    with N hn hN
  have hh : K (k N) ≤ N := Nat.findGreatest_spec (P := fun j => K j ≤ N)
    (Nat.zero_le (u N)) hN
  rw [← dist_eq_norm]
  exact (hK (k N) N hh n (Finset.mem_range.mpr hn) i).le


variable {I : Type} [Fintype I] [DecidableEq I] {G : Grid I} {δ : ℝ}

/-- One sequence is used for every positive modulus, independent of
    the choice of p-adic test functions. -/
structure GoodCut (G : Grid I) (δ : ℝ) (k : ℕ → ℕ) : Prop where
  grows : Tendsto k atTop atTop
  classes : ∀ (m : ℕ) [NeZero m] (r : I → ZMod m),
    Tendsto (fun N => G.coset r (k N) N) atTop
      (𝓝 (Covolume.factorReal / δ / (m : ℝ)^Fintype.card I))

theorem diagonal (hg : G.Sound δ) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ k : ℕ → ℕ, GoodCut G δ k ∧ (∀ N, k N ≤ u N) ∧ (Monotone u → Monotone k) := by
  obtain ⟨k,hk,hku,hmono,h⟩ := chooseDiagonal (T := fun n => I → ZMod (n+1))
    (fun _ r => G.coset r) _ (fun _ r j => G.coset_limit hg r j) hu
  refine ⟨k,⟨hk,?_⟩,hku,hmono⟩
  intro m hm r
  have hp := hg.pos
  have hd := hg.density
  have hm' : 0 < m := NeZero.pos _
  have ht := (hg.total.div_const ((m : ℝ)^Fintype.card I)).div_const (G.arch * δ)
  have hc : G.arch * Covolume.factorReal / (m : ℝ)^Fintype.card I /
      (G.arch * δ) = Covolume.factorReal / δ / (m : ℝ)^Fintype.card I := by field_simp
  rw [hc] at ht
  cases m with
  | zero => exact (hm.out rfl).elim
  | succ m =>
    have ha := (h m r).add (ht.comp hk)
    rw [zero_add] at ha
    exact ha.congr' (Eventually.of_forall fun N => sub_add_cancel _ _)


/-- For each individual pair of cutoffs only finitely many integer
    representatives have nonzero weight. -/
theorem finite_truncAt_of_bound (k N : ℕ) (hp : 0 < G.R N) {A : ℝ}
    (hA : ∀ x, A < ‖x‖ → G.trunc k x = 0) :
    Function.HasFiniteSupport (truncAt G k N) := by
  let c : ℤ := ⌊A * G.R N⌋
  apply (Set.finite_Icc (fun _ : I => -c) (fun _ => c)).subset
  intro x hx
  have h : ‖fun i => (x i : ℝ) / G.R N‖ ≤ A := by
    by_contra! hn
    exact hx (by simp [truncAt,hA _ hn])
  have hi (i : I) : |x i| ≤ c := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    have ht := (norm_le_pi_norm _ i).trans h
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp] at ht
    exact (div_le_iff₀ hp).mp ht
  exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

theorem finite_truncAt (hg : G.Sound δ) (k N : ℕ) (hp : 0 < G.R N) :
    Function.HasFiniteSupport (truncAt G k N) := by
  obtain ⟨_,_,hA,_⟩ := hg.compact k
  exact finite_truncAt_of_bound k N hp hA


/-- At finitely many heights, the label count or scale might vanish.
    Use the zero measure at these heights. -/
def gridWeights (hg : G.Sound δ) (hn : ∀ j x, 0 ≤ G.trunc j x)
    (k : ℕ → ℕ) : Weights I where
  a N := if 0 < G.R N ∧ 0 < G.den N then truncAt G (k N) N else 0
  nn N x := by
    split
    · next h =>
      exact div_nonneg (div_nonneg (hn _ _) (pow_nonneg h.1.le _)) h.2.le
    · exact le_rfl
  sum N := by
    split
    · next h => exact summable_of_hasFiniteSupport (finite_truncAt hg _ _ h.1)
    · exact summable_zero

theorem gridWeights_eq (hg : G.Sound δ) (hn : ∀ j x, 0 ≤ G.trunc j x) (k : ℕ → ℕ) :
    ∀ᶠ N in atTop, (gridWeights hg hn k).a N = truncAt G (k N) N := by
  filter_upwards [hg.radius.eventually (eventually_gt_atTop 0),
    hg.labels.eventually (lt_mem_nhds (mul_pos hg.pos hg.density))] with N hr hd
  exact ite_eq_left ⟨hr,hd⟩


variable (t : Tests I) {P q : ℕ} {k : ℕ → ℕ}

theorem diagonal_counts (hg : G.Sound (labelDensity t P))
    (hn : ∀ j x, 0 ≤ G.trunc j x) (hk : GoodCut G (labelDensity t P) k) :
    let W := gridWeights hg hn k
    (data t W).part.Counts ((data t W).mass P) (empirical t W) := by
  intro W n i
  obtain ⟨r,rfl⟩ := (crt_bijective t n).2 i
  have hs := Digit.cells (data t W) (digits t) n (crt t n r)
  have hp : 0 ≤ (data t W).scale P := by
    apply div_nonneg _ hg.density.le
    rw [Covolume.factorReal, Covolume.groupReal_eq]
    positivity
  change Tendsto (fun N => (empirical t W N).real (cell t n (crt t n r))) atTop
    (𝓝 (((data t W).mass P).real ((Digit.parts (digits t)).residue n (crt t n r))))
  erw [(data t W).local_cell_mass hs hp]
  refine (hk.classes (M t n) r).congr' ?_
  filter_upwards [gridWeights_eq hg hn k] with N hN
  change W.a N = _ at hN
  rw [cell_count,hN,lift_trunc]


/-- The limiting measure and all the finite-prime chart data are valid
    on the integer tensors weighted by the expanding real windows. -/
theorem diagonal_sound (hl : LocalInput t P q) (hg : G.Sound (labelDensity t P))
    (hn : ∀ j x, 0 ≤ G.trunc j x) (hk : GoodCut G (labelDensity t P) k) :
    (data t (gridWeights hg hn k)).Sound P q :=
  soundOfCounts t _ hl (diagonal_counts t hg hn hk)

variable (R : ℕ) (cusp : ℕ → ℝ) (irred : ℕ → Set (I → ℤ)) {f : ℕ → ℝ}

theorem diagonal_body (hl : LocalInput t P q) (hq : q.Prime) (hle : q ≤ P)
    (hg : G.Sound (labelDensity t P)) (hn : ∀ j x, 0 ≤ G.trunc j x)
    (hk : GoodCut G (labelDensity t P) k)
    (hu : HitInput t (gridWeights hg hn k) R irred P)
    (he : OrbitCount t (gridWeights hg hn k) cusp irred P f) :
    (body t (gridWeights hg hn k) P R cusp irred).Sound P f := by
  have hd := diagonal_sound t hl hg hn hk
  exact (auxiliary t R cusp irred).body_sound _ hd hq hle
    (aux_sound t _ R cusp irred hd hu he)

theorem diagonal_unrestricted (hl : LocalInput t P 0)
    (hg : G.Sound (labelDensity t P)) (hn : ∀ j x, 0 ≤ G.trunc j x)
    (hk : GoodCut G (labelDensity t P) k)
    (he : ∀ᶠ N in atTop, f N = mainTotal t (gridWeights hg hn k) P N) :
    FixedCounts f (4 * volume P) := by
  have hd := diagonal_sound t hl hg hn hk
  exact (data t _).unrestricted hd <| he.mono fun N h => h.trans (main_eq t _ hd N)

#print axioms diagonal
#print axioms diagonal_counts
#print axioms diagonal_body
#print axioms diagonal_unrestricted

end TwoMarked.Comparison.Tensor
