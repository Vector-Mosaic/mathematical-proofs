import ComparisonLocal
import ComparisonAdelicHaar

/-! Integral tensor adeles with normalized Haar, finite partitions, and
    simultaneous congruence classes on the diagonal integer lattice. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor

/-- The row and column indices of the 12|34 flattening. -/
abbrev Index := Fin 4 × Fin 4

variable (I : Type) [Fintype I] [DecidableEq I]

structure Test (p : ℕ) [Fact p.Prime] where
  density : ℝ
  weight : (I → ℤ_[p]) → ℝ
  hit : Set (I → ℤ_[p])

/-- A single place, including a singleton at each non-prime index. -/
structure Place where
  X : Type
  top : TopologicalSpace X
  meas : MeasurableSpace X
  single : MeasurableSingletonClass X
  haar : Measure X
  prob : IsProbabilityMeasure haar
  digit : Digit X haar (Fintype.card I)
  diag : (I → ℤ) → X
  density : ℝ
  wt : X → ℝ
  hit : Set X

attribute [local instance] Place.top Place.meas Place.single Place.prob

abbrev Tests := ∀ (p : ℕ) [Fact p.Prime], Test I p

variable {I}

def primePlace {p : ℕ} [Fact p.Prime] (t : Test I p) : Place I where
  X := I → ℤ_[p]
  top := inferInstance
  meas := inferInstance
  single := inferInstance
  haar := PadicBox.μ p I
  prob := inferInstance
  digit := Digit.padic (PadicBox.μ p I)
  diag z := fun i => z i
  density := t.density
  wt := t.weight
  hit := t.hit

def dummy (I : Type) [Fintype I] : Place I where
  X := Unit
  top := inferInstance
  meas := inferInstance
  single := inferInstance
  haar := Measure.dirac ()
  prob := inferInstance
  digit := Digit.unit _ _
  diag _ := ()
  density := 1
  wt _ := 1
  hit := ∅

def place (t : Tests I) (p : ℕ) : Place I :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    primePlace (t p)
  else dummy I

variable (t : Tests I)

abbrev Space := ∀ p, (place t p).X

def embed (z : I → ℤ) : Space t := fun p => (place t p).diag z

def digits (p : ℕ) := (place t p).digit

def modAt (p n : ℕ) := (digits t p).modulus n

theorem modulus (p n : ℕ) : modAt t p n = if p.Prime then p^n else 1 := by
  unfold modAt digits place
  by_cases h : p.Prime
  · rw [dite_eq_left h, ite_eq_left h]; rfl
  · rw [dite_eq_right h, ite_eq_right h]; rfl

theorem congr_prime {p : ℕ} [Fact p.Prime] (w : Test I p) (n : ℕ) (x y : I → ℤ) :
    (primePlace w).digit.code n ((primePlace w).diag x) =
      (primePlace w).digit.code n ((primePlace w).diag y) ↔
    ∀ i, ((p^n : ℕ) : ℤ) ∣ y i - x i := by
  change Digit.encode p n I (PadicCell.reduce n (fun i => (x i : ℤ_[p]))) =
    Digit.encode p n I (PadicCell.reduce n (fun i => (y i : ℤ_[p]))) ↔ _
  rw [Equiv.apply_eq_iff_eq, funext_iff]
  apply forall_congr'
  intro i
  change PadicInt.toZModPow n (x i) = PadicInt.toZModPow n (y i) ↔ _
  rw [map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]

theorem congr_place (p n : ℕ) (x y : I → ℤ) :
    (digits t p).code n (embed t x p) = (digits t p).code n (embed t y p) ↔
    ∀ i, (modAt t p n : ℤ) ∣ y i - x i := by
  let pred (a : Place I) := a.digit.code n (a.diag x) = a.digit.code n (a.diag y) ↔
    ∀ i, (a.digit.modulus n : ℤ) ∣ y i - x i
  change pred (place t p)
  unfold place
  split
  next hp =>
    let : Fact p.Prime := ⟨hp⟩
    exact congr_prime (t p) n x y
  next => exact iff_of_true rfl (fun i => by change ((1 : ℕ) : ℤ) ∣ _; simp)


def M (n : ℕ) := Digit.modulusAt (digits t) n

instance nz (n : ℕ) : NeZero (M t n) := ⟨(Digit.modulus_pos (digits t) n).ne'⟩

def key (n : ℕ) (x : I → ℤ) := Digit.joint (digits t) n (embed t x)

theorem coprime (n : ℕ) {p r : ℕ} (hne : p ≠ r) :
    Nat.Coprime (modAt t p n) (modAt t r n) := by
  rw [modulus, modulus]
  split_ifs with hp hr
  · exact Nat.coprime_pow_primes n n hp hr hne
  · exact Nat.coprime_one_right _
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_left _

theorem key_iff (n : ℕ) (x y : I → ℤ) :
    key t n x = key t n y ↔ ∀ i, (M t n : ℤ) ∣ y i - x i := by
  rw [key, key, Digit.joint, Digit.joint, Equiv.apply_eq_iff_eq, funext_iff]
  constructor
  · intro h i
    change ((∏ p ∈ Finset.range n, modAt t p n : ℕ) : ℤ) ∣ _
    rw [Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hne => (coprime t n hne).isCoprime) ?_
    intro p hp
    exact (congr_place t p n x y).mp (h ⟨p, Finset.mem_range.mp hp⟩) i
  · intro h p
    apply (congr_place t p n x y).mpr
    intro i
    exact dvd_trans (Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun q => modAt t q n) (Finset.mem_range.mpr p.isLt))) (h i)

abbrev CellKey (n : ℕ) := Fin (Fintype.card (Digit.Keys (digits t) n))

def crt (n : ℕ) (r : I → ZMod (M t n)) : CellKey t n :=
  key t n (fun i => (r i).val)

theorem key_iff_residue (n : ℕ) (x : I → ℤ) (r : I → ZMod (M t n)) :
    key t n x = crt t n r ↔ ∀ i, (x i : ZMod (M t n)) = r i := by
  rw [crt, key_iff]
  apply forall_congr'
  intro i
  rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem crt_bijective (n : ℕ) : Function.Bijective (crt t n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro r s h
    ext i
    have e := (key_iff_residue t n (fun i => (r i).val) s).mp h i
    simpa using e
  · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    change _ = Fintype.card ((p : Fin n) → Fin ((modAt t p n)^Fintype.card I))
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun p => (modAt t p n)^Fintype.card I), Finset.prod_pow]
    rfl


/-- Representatives on the diagonal lattice. -/
def lift {m : ℕ} (r : I → ZMod m) (z : I → ℤ) : I → ℤ :=
  fun i => (m : ℤ) * z i + (r i).val

omit [Fintype I] [DecidableEq I] in
theorem lift_inj {m : ℕ} [NeZero m] (r : I → ZMod m) : Function.Injective (lift r) := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne m) : (m : ℤ) ≠ 0)
    (add_right_cancel (congrFun h i : (m : ℤ) * x i + ((r i).val : ℤ) =
      (m : ℤ) * y i + ((r i).val : ℤ)))

omit [Fintype I] [DecidableEq I] in
theorem lift_range {m : ℕ} [NeZero m] (r : I → ZMod m) (x : I → ℤ) :
    x ∈ Set.range (lift r) ↔ ∀ i, (x i : ZMod m) = r i := by
  constructor
  · rintro ⟨z,rfl⟩ i
    simp [lift]
  · intro h
    have hd (i : I) : (m : ℤ) ∣ x i - (r i).val := by
      rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
        ZMod.natCast_zmod_val, h]
    choose z hz using hd
    exact ⟨z,funext fun i => eq_sub_iff_add_eq.mp (hz i).symm⟩

def cell (n : ℕ) (c : CellKey t n) : Set (Space t) :=
  (Digit.parts (digits t)).residue n c

theorem cell_preimage (n : ℕ) (r : I → ZMod (M t n)) :
    embed t ⁻¹' cell t n (crt t n r) = Set.range (lift r) := by
  ext x
  exact (key_iff_residue t n x r).trans (lift_range r x).symm

/-- Nonnegative, summable contributions of integral tensors, with label
    normalization already applied. All real-place restrictions belong here. -/
structure Weights (I : Type) where
  a : ℕ → (I → ℤ) → ℝ
  nn : ∀ N x, 0 ≤ a N x
  sum : ∀ N, Summable (a N)

variable (W : Weights I)

/-- The empirical measure is the diagonal image of the weighted integer grid. -/
def empirical (N : ℕ) : Measure (Space t) :=
  Measure.sum (fun x => ENNReal.ofReal (W.a N x) • Measure.dirac (embed t x))

instance finite (N : ℕ) : IsFiniteMeasure (empirical t W N) := by
  constructor
  rw [empirical, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (W.nn N) (W.sum N)]
  exact ENNReal.ofReal_lt_top

theorem integral_empirical {N : ℕ} (f : Space t → ℝ) (hf : Integrable f (empirical t W N)) :
    (∫ x, f x ∂empirical t W N) = ∑' x, W.a N x * f (embed t x) := by
  rw [empirical, integral_sum_measure hf]
  apply tsum_congr
  intro x
  rw [integral_smul_measure, ENNReal.toReal_ofReal (W.nn N x), smul_eq_mul, integral_dirac]


/-- Exact simultaneous CRT cell formula before any limit or truncation. -/
theorem cell_count (n N : ℕ) (r : I → ZMod (M t n)) :
    (empirical t W N).real (cell t n (crt t n r)) = ∑' z, W.a N (lift r z) := by
  let S := cell t n (crt t n r)
  have hs : MeasurableSet S := (Digit.parts (digits t)).measurable_residue _ _
  have hin : Integrable (S.indicator (fun _ => (1 : ℝ))) (empirical t W N) :=
    (integrable_const _).indicator hs
  have hu := integral_empirical t W _ hin
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one] at hu
  refine hu.trans ?_
  have he (x : I → ℤ) : embed t x ∈ S ↔ x ∈ Set.range (lift r) :=
    Set.ext_iff.mp (cell_preimage t n r) x
  have ht : Function.support (fun x => W.a N x *
      S.indicator (fun _ => (1 : ℝ)) (embed t x)) ⊆ Set.range (lift r) := by
    intro x hx
    by_contra hn
    exact hx (by simp [Set.indicator_of_notMem (mt (he x).mp hn)])
  rw [← (lift_inj r).tsum_eq ht]
  apply tsum_congr
  intro z
  rw [Set.indicator_of_mem ((he _).mpr ⟨z,rfl⟩), mul_one]

/-- The diagonal map is faithful even before using CRT. -/
theorem embed_injective : Function.Injective (embed t) := by
  intro x y he
  have h (p : ℕ) : (place t p).diag x = (place t p).diag y := congrFun he p
  have H := h 2
  let pred (a : Place I) := a.diag x = a.diag y
  change pred (place t 2) at H
  rw [place, dite_eq_left Nat.prime_two] at H
  change (fun i => (x i : ℤ_[2])) = fun i => (y i : ℤ_[2]) at H
  exact funext fun i => Int.cast_injective (congrFun H i)

def eval (p : ℕ) (z : I → ℤ) : ℝ := (place t p).wt (embed t z p)
def hits (p : ℕ) (z : I → ℤ) : Prop := embed t z p ∈ (place t p).hit
def density (p : ℕ) : ℝ := (place t p).density


theorem eval_prime {p : ℕ} [hp : Fact p.Prime] (z : I → ℤ) :
    eval t p z = (t p).weight (fun i => z i) := by
  let val (a : Place I) := a.wt (a.diag z)
  change val (place t p) = _
  rw [place, dite_eq_left hp.out]
  rfl

theorem hit_prime {p : ℕ} [hp : Fact p.Prime] (z : I → ℤ) :
    hits t p z ↔ (fun i => (z i : ℤ_[p])) ∈ (t p).hit := by
  let val (a : Place I) := a.diag z ∈ a.hit
  change val (place t p) ↔ _
  rw [place, dite_eq_left hp.out]
  rfl

theorem density_prime {p : ℕ} [hp : Fact p.Prime] :
    density t p = (t p).density := by rw [density,place,dite_eq_left hp.out]; rfl


def data : Adelic (fun p => (place t p).X) where
  μ p := (place t p).haar
  prob p := (place t p).prob
  density := density t
  wt p := (place t p).wt
  part := Digit.parts (digits t)
  emp := empirical t W

def auxiliary (R : ℕ) (cusp : ℕ → ℝ) (irred : ℕ → Set (I → ℤ)) :
    AuxiliaryData (fun p => (place t p).X) where
  hit p := (place t p).hit
  irred N := embed t '' irred N
  bound := R
  cusp := cusp

def body (P R : ℕ) (cusp : ℕ → ℝ) (irred : ℕ → Set (I → ℤ)) : Body (Space t) :=
  (auxiliary t R cusp irred).body (data t W) P

def atCut (P : ℕ) (z : I → ℤ) : ℝ := ∏ p ∈ (P+1).primesBelow, eval t p z


/-- The Archimedean truncation on the integer grid. -/
def truncAt (G : Grid I) (k N : ℕ) (x : I → ℤ) : ℝ :=
  G.trunc k (fun i => (x i : ℝ) / G.R N) / G.R N ^ Fintype.card I / G.den N

omit [DecidableEq I] in
theorem lift_trunc (G : Grid I) (k N : ℕ) {m : ℕ} (r : I → ZMod m) :
    (∑' z, truncAt G k N (lift r z)) = G.coset r k N := by
  simp only [truncAt,lift,Int.cast_add,Int.cast_mul,Int.cast_natCast,tsum_div_const,Grid.coset]

/-- One total error bound controls all fixed CRT cells. This bound
    concerns only absolute masses of real-place representative weights. -/
def Truncation (G : Grid I) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ k, ∀ᶠ N in atTop,
    Summable (fun x => |W.a N x - truncAt G k N x|) ∧
    (∑' x, |W.a N x - truncAt G k N x|) ≤ E k

theorem approaches (G : Grid I) (h : Truncation W G) (n : ℕ) (r : I → ZMod (M t n)) :
    G.Approaches r (fun N => (empirical t W N).real (cell t n (crt t n r))) := by
  obtain ⟨E,he,hb⟩ := h
  refine ⟨E,he,fun k => ?_⟩
  filter_upwards [hb k] with N hn
  rw [cell_count, ← lift_trunc]
  have hs : Summable (fun z => ‖W.a N (lift r z) - truncAt G k N (lift r z)‖) := by
    simp only [Real.norm_eq_abs]
    exact hn.1.comp_injective (lift_inj r)
  have hw : Summable (fun z => W.a N (lift r z)) := (W.sum N).comp_injective (lift_inj r)
  have ht : Summable (fun z => truncAt G k N (lift r z)) := by
    simpa only [sub_sub_cancel] using hw.sub hs.of_norm
  rw [← hw.tsum_sub ht, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans (le_trans ?_ hn.2)
  simp only [Real.norm_eq_abs]
  exact tsum_comp_le_tsum_of_inj hn.1 (fun x => abs_nonneg _) (lift_inj r)


def labelDensity (P : ℕ) : ℝ := ∏ p ∈ (P+1).primesBelow, density t p

theorem counts {P : ℕ} {G : Grid I} (hg : G.Sound (labelDensity t P))
    (hw : Truncation W G) :
    (data t W).part.Counts ((data t W).mass P) (empirical t W) := by
  apply Digit.count_cells (data t W) (digits t) rfl G hg
  intro n i
  obtain ⟨r,rfl⟩ := (crt_bijective t n).2 i
  exact ⟨r,approaches t W G hw n r⟩

/-- The local hypotheses live on the integral p-adic tensor boxes. -/
structure LocalInput (P q : ℕ) : Prop where
  cut : 3 ≤ P
  pos : ∀ (p : ℕ) [Fact p.Prime], 0 < (t p).density
  one : ∀ (p : ℕ) [Fact p.Prime], P < p → (t p).density = 1
  regular : ∀ (p : ℕ) [Fact p.Prime], Valid (PadicBox.μ p I) (t p).weight
  charts : ∀ (p : ℕ) [Fact p.Prime],
    Charts (PadicBox.μ p I) (t p).weight (t p).density q p

variable {P q : ℕ}


theorem soundOfCounts (hl : LocalInput t P q)
    (hc : (data t W).part.Counts ((data t W).mass P) (empirical t W)) :
    (data t W).Sound P q := by
  refine ⟨hl.cut,?_,?_,?_,?_,finite t W,hc⟩
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    change 0 < density t p
    rw [density_prime]
    exact hl.pos p
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    change P < p → density t p = 1
    rw [density_prime]
    exact hl.one p
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    let good (a : Place I) := Valid a.haar a.wt
    change good (place t p)
    rw [place, dite_eq_left hp]
    exact hl.regular p
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    let good (a : Place I) := Charts a.haar a.wt a.density q p
    change good (place t p)
    rw [place, dite_eq_left hp]
    exact hl.charts p

theorem sound (hl : LocalInput t P q) (G : Grid I) (hg : G.Sound (labelDensity t P))
    (hw : Truncation W G) : (data t W).Sound P q :=
  soundOfCounts t W hl (counts t W hg hw)

theorem ae_empirical {N : ℕ} {F : Space t → Prop}
    (h : ∀ z, 0 < W.a N z → F (embed t z)) : ∀ᵐ x ∂empirical t W N, F x := by
  apply Measure.ae_sum_iff.mpr
  intro z
  rcases (W.nn N z).eq_or_lt with hz | hp
  · simp [← hz]
  apply Measure.ae_smul_measure
  rw [ae_dirac_eq]
  exact h z hp

variable (R : ℕ) (cusp : ℕ → ℝ) (irred : ℕ → Set (I → ℤ))

def strictTotal (P N : ℕ) : ℝ :=
  ∑' z, W.a N z * (if z ∈ irred N then atCut t P z else 0)

def mainTotal (P N : ℕ) : ℝ := ∑' z, W.a N z * atCut t P z

theorem main_eq (hd : (data t W).Sound P q) (N : ℕ) :
    mainTotal t W P N = ∫ x, (data t W).base P x ∂empirical t W N := by
  rw [integral_empirical _ _ _ ((data t W).base_ok hd).integrable]
  rfl

theorem irr_meas (N : ℕ) : MeasurableSet (embed t '' irred N) :=
  ((Set.to_countable _).image _).measurableSet

theorem strict_eq (hd : (data t W).Sound P q) (N : ℕ) :
    strictTotal t W irred P N =
      ∫ x, (embed t '' irred N).indicator ((data t W).base P) x ∂empirical t W N := by
  rw [integral_empirical t W _
    (((data t W).base_ok hd).integrable.indicator (irr_meas t irred N))]
  apply tsum_congr
  intro z
  simp only [Set.indicator, (embed_injective t).mem_set_image]
  rfl


/-- The strict witness tests inside a single prime box. The requirement
    about rational roots is tested on the actual integral diagonal. -/
structure HitInput (P : ℕ) : Prop where
  cut : P ≤ R
  large : 100 ≤ R
  weight : ∀ (p : ℕ) [Fact p.Prime], R < p →
    Valid (PadicBox.μ p I) ((t p).hit.indicator (t p).weight)
  split : ∀ (p : ℕ) [Fact p.Prime], R < p →
    SplitCharts (PadicBox.μ p I) ((t p).hit.indicator (t p).weight) p
  forces : ∀ N z, 0 < W.a N z → 0 < atCut t P z →
    ∀ p : ℕ, p.Prime → R < p → hits t p z → z ∈ irred N

/-- The real contribution in the cusp and the comparison between the
    finite orbit sum and a weighted integer-lattice sum. -/
structure OrbitCount (P : ℕ) (f : ℕ → ℝ) : Prop where
  counts : ∀ᶠ N in atTop, f N = strictTotal t W irred P N + cusp N
  nonneg : ∀ N, 0 ≤ cusp N
  small : Tendsto cusp atTop (𝓝 0)

variable {f : ℕ → ℝ}

theorem aux_sound (hd : (data t W).Sound P q)
    (hu : HitInput t W R irred P) (he : OrbitCount t W cusp irred P f) :
    (auxiliary t R cusp irred).Sound (data t W) P f := by
  refine ⟨hu.cut,hu.large,?_,?_,irr_meas t irred,?_,?_,he.nonneg,he.small⟩
  · intro p hp hl
    let : Fact p.Prime := ⟨hp⟩
    let pred (a : Place I) := Valid a.haar (a.hit.indicator a.wt)
    change pred (place t p)
    rw [place, dite_eq_left hp]
    exact hu.weight p hl
  · intro p hp hl
    let : Fact p.Prime := ⟨hp⟩
    let pred (a : Place I) := SplitCharts a.haar (a.hit.indicator a.wt) p
    change pred (place t p)
    rw [place, dite_eq_left hp]
    exact hu.split p hl
  · intro N
    apply ae_empirical t W
    intro z hz hw p hp hl hh
    exact ⟨z,hu.forces N z hz hw p hp hl hh,rfl⟩
  · filter_upwards [he.counts] with N hn
    rw [hn, strict_eq t W irred hd]
    rfl

/-- The actual empirical Body on the product of integral tensor spaces. -/
theorem body_sound (hl : LocalInput t P q) (hq : q.Prime) (hle : q ≤ P)
    (G : Grid I) (hg : G.Sound (labelDensity t P)) (hw : Truncation W G)
    (hu : HitInput t W R irred P) (he : OrbitCount t W cusp irred P f) :
    (body t W P R cusp irred).Sound P f := by
  have hd := sound t W hl G hg hw
  exact (auxiliary t R cusp irred).body_sound (data t W) hd hq hle
    (aux_sound t W R cusp irred hd hu he)

theorem witness (hl : LocalInput t P q) (hq : q.Prime) (hle : q ≤ P)
    (G : Grid I) (hg : G.Sound (labelDensity t P)) (hw : Truncation W G)
    (hu : HitInput t W R irred P) (he : OrbitCount t W cusp irred P f) :
    WitnessInputs P f :=
  ⟨_,_,_,_,body_sound t W R cusp irred hl hq hle G hg hw hu he⟩

theorem unrestricted (hl : LocalInput t P 0)
    (G : Grid I) (hg : G.Sound (labelDensity t P)) (hw : Truncation W G)
    (he : ∀ᶠ N in atTop, f N = mainTotal t W P N) :
    FixedCounts f (4 * volume P) := by
  have hd := sound t W hl G hg hw
  exact (data t W).unrestricted hd <| he.mono fun N h => h.trans (main_eq t W hd N)


#print axioms crt_bijective
#print axioms cell_count
#print axioms counts
#print axioms body_sound
#print axioms witness
#print axioms unrestricted

end TwoMarked.Comparison.Tensor

