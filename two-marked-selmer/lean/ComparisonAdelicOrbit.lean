import ComparisonAdelicHit
import ComparisonLabelMembership
import RealCountFamily
import RealCountHeight

/-! # Occupied and missed integral orbits

At height N the real window has radius (k(N)+1) N^(1/24).
Every occupied eligible irreducible orbit contributes its finite-prime
weight exactly once. The comparison for the unrestricted upper count
also keeps tensors outside the eligible locus. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor
open Coverage Exhaust RealCount Glue

def missing (k : ℕ → ℕ) (N : ℕ) (o : IntegralOrbit) : ℝ :=
  if (members (realRadius N) (k N+1) o).Nonempty then 0 else 1

def occupied (k : ℕ → ℕ) (q P N : ℕ) (x : Label) : ℝ :=
  ∑ o ∈ (Mask.W q P x).raw, (1 - missing k N o) * (Mask.W q P x).truncated P o

def missingRaw (k : ℕ → ℕ) (q P N : ℕ) (x : Label) : ℝ :=
  ∑ o ∈ (Mask.W q P x).raw, missing k N o

def missingWeighted (k : ℕ → ℕ) (q P N : ℕ) (x : Label) : ℝ :=
  ∑ o ∈ (Mask.W q P x).raw, missing k N o * (Mask.W q P x).truncated P o

theorem missing_mem (k : ℕ → ℕ) (N : ℕ) (o : IntegralOrbit) :
    missing k N o ∈ Set.Icc (0:ℝ) 1 := by
  unfold missing
  split <;> simp


variable {m N q P : ℕ} (u : Quad m) (k : ℕ → ℕ)

theorem atCut_bounds (q P : ℕ) (z : ZPoint) :
    0 ≤ atCut (tests u q) P z ∧ atCut (tests u q) P z ≤ 1 := by
  have h (p) (hp : p ∈ (P+1).primesBelow) :
      0 ≤ eval (tests u q) p z ∧ eval (tests u q) p z ≤ 1 := by
    let : Fact p.Prime := ⟨(Nat.mem_primesBelow.mp hp).2⟩
    rw [eval_prime]
    exact (valid_weight u q p).bounds _
  refine ⟨Finset.prod_nonneg (fun p hp => (h p hp).1),?_⟩
  calc
    _ ≤ ∏ _p ∈ (P+1).primesBelow, (1:ℝ) :=
      Finset.prod_le_prod₀ (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
    _ = 1 := Finset.prod_const_one

def carried (q P N : ℕ) (z : ZPoint) : ℝ :=
  if ∃ x ∈ unitFamily u N, integralOrbit (tensor z) ∈ (Mask.W q P x).raw
  then (latticeWeights u k).a N z * atCut (tests u q) P z else 0

theorem raw_free {x : Label} {o : IntegralOrbit} (ho : o ∈ (Mask.W q P x).raw) :
    Free (forget o) :=
  (free_of (forget_out o)).mpr
    (Mask.trivial (Mask.member ho).1 (Mask.passes ho (integralOrbit_out o)).label)

theorem carried_le (q P N : ℕ) (z : ZPoint) : 0 ≤ carried u k q P N z ∧
    carried u k q P N z ≤ (latticeWeights u k).a N z * atCut (tests u q) P z := by
  have ht := mul_nonneg ((latticeWeights u k).nn N z) (atCut_bounds u q P z).1
  unfold carried
  split
  · exact ⟨ht,le_rfl⟩
  · exact ⟨le_rfl,ht⟩


theorem carried_sum (q P : ℕ) (hN : 0 < N) :
    (∑' z, carried u k q P N z) = avg (unitFamily u N) (occupied k q P N) := by
  let S := Mask.group q P (unitFamily u N)
  let o (a : Mask.Item) := a.2
  let w (a : Mask.Item) := (Mask.W q P a.1).truncated P a.2 /
    ((unitFamily u N).card : ℝ)
  have ho : Set.InjOn o ↑S := fun _ ha _ hb h => Mask.item_injective ha hb h
  have hf : ∀ a ∈ S, Free (forget (o a)) :=
    fun _ ha => raw_free (Mask.mem_group.mp ha).2
  have hr := realRadius_pos hN
  refine (sum_free_family hr (k N+1) S o ho hf (carried u k q P N) w ?_ ?_).trans ?_

  · intro z hz
    unfold carried at hz
    split at hz
    next h =>
      obtain ⟨x,hx,ho'⟩ := h
      refine ⟨⟨x,integralOrbit (tensor z)⟩,Mask.mem_group.mpr ⟨hx,ho'⟩,?_⟩
      by_contra h
      have hz' := gridWeight_eq_zero (z := z) (n := k N+1) hr h
      rw [latticeWeights_apply u k hN, show (fun i => (z i : ℝ) / realRadius N) =
        scaled (realRadius N) z from rfl, hz', zero_div, zero_mul] at hz
      exact hz rfl
    next => exact (hz rfl).elim
  · intro a ha z hz
    obtain ⟨hx,hraw⟩ := Mask.mem_group.mp ha
    have he : integralOrbit (tensor z) = a.2 := ((mem_members hr).mp hz).1
    have hu : Frequency.residue m a.1 = u := Finset.mem_singleton.mp (mem_below.mp hx).1
    have hm : integralOrbit (integralMat z) ∈ (Mask.W q P a.1).raw :=
      he.symm ▸ hraw
    rw [carried,ite_eq_left (Exists.intro a.1 (And.intro hx hm)),latticeWeights_apply _ _ hN,
      atCut_eq_window hu hm]
    change _ / _ * (Mask.W q P a.1).truncated P (integralOrbit (tensor z)) = _
    rw [he, div_mul_eq_mul_div]
    rw [mul_div_assoc]
    rfl
  · rw [avg,Finset.sum_div]
    unfold S Mask.group
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold occupied
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [missing,o,w]
    split <;> simp


theorem carried_le_main (q P : ℕ) (hN : 0 < N) :
    avg (unitFamily u N) (occupied k q P N) ≤
      mainTotal (tests u q) (latticeWeights u k) P N := by
  rw [← carried_sum u k q P hN]
  have hs : Summable (fun z => (latticeWeights u k).a N z * atCut (tests u q) P z) :=
    Summable.of_nonneg_of_le
      (fun z => mul_nonneg ((latticeWeights u k).nn N z) (atCut_bounds u q P z).1)
      (fun z => mul_le_of_le_one_right ((latticeWeights u k).nn N z)
        (atCut_bounds u q P z).2) ((latticeWeights u k).sum N)
  exact Summable.tsum_le_tsum (fun z => (carried_le u k q P N z).2)
    (Summable.of_nonneg_of_le (fun z => (carried_le u k q P N z).1)
      (fun z => (carried_le u k q P N z).2) hs) hs

theorem occupied_le_main (P : ℕ) (hN : 0 < N) :
    avg (below Set.univ N) (occupied k 0 P N) ≤
      mainTotal (tests (0 : Quad 1) 0) (latticeWeights (0 : Quad 1) k) P N := by
  rw [← unitFamily_one]
  exact carried_le_main _ _ _ _ hN


theorem realRadius_pow24 (N : ℕ) : realRadius N ^ 24 = (N : ℝ) := by
  rw [realRadius, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem occupied_eq_strict [NeZero m] (hw : Exhaust.Witnessed u)
    (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P) (hN : 0 < N) :
    avg (unitFamily u N) (occupied k q P N) =
      strictTotal (tests u q) (latticeWeights u k) irreducibles P N := by
  rw [← carried_sum u k q P hN]
  apply tsum_congr
  intro z
  unfold carried
  split
  · next he =>
    obtain ⟨x,_,ho⟩ := he
    have hi : z ∈ irreducibles N := (Mask.passes ho rfl).irred
    rw [ite_eq_left hi]
  next he =>
    split
    · next hi =>
      by_contra h
      have h' := Ne.symm h
      have hz := (mul_ne_zero_iff.mp h').1
      have hc := (mul_ne_zero_iff.mp h').2
      have hr := realRadius_pos hN
      have hh : normalize (realRadius N) (tensor z) ∈ unitTensors := by
        by_contra hn
        have hx := gridWeight_eq_zero (z := z) (n := k N+1) hr (fun h =>
          hn ((mem_members hr).mp h).2.1)
        rw [latticeWeights_apply u k hN, show (fun i => (z i : ℝ) / realRadius N) =
          scaled (realRadius N) z from rfl, hx,zero_div] at hz
        exact hz rfl
      have ha : LocalLift.Soluble (Mask.real (ratMat z)) :=
        (normalized_soluble hr (tensor z)).mp hh.2.2
      have ht (y : Label) (hy : HasLabel z y) : height y ≤ N :=
        (normalized_height (B := tensor z) hr (realRadius_pow24 N) hy).mp hh.1
      exact he (witnessed_window hw hP hm hq hc hi ha ht).exists
    · rw [mul_zero]


theorem missingRaw_sum (q P N : ℕ) (F : Finset Label) :
    (∑ x ∈ F, missingRaw k q P N x) =
      ((missed (realRadius N) (k N+1) (Mask.group q P F)
        (fun a => a.2)).card : ℝ) := by
  let f (a : Mask.Item) := missing k N a.2
  have he : (∑ a ∈ Mask.group q P F, f a) = (∑ x ∈ F, missingRaw k q P N x) := by
    rw [Mask.group,Finset.sum_sigma]
    rfl
  rw [← he, missed, ← Finset.sum_boole]
  exact Finset.sum_congr rfl fun a _ => by simp only [f,missing,ite_not]

theorem missingRaw_bound (q P : ℕ) (hN : 0 < N) (R : Set Label) :
    (∑ x ∈ below R N, missingRaw k q P N x) ≤
      missCost Mask.constant (realRadius N) (k N+1) := by
  rw [missingRaw_sum]
  have hr := realRadius_pos hN
  have hs : Mask.orbitScale Mask.constant N = Mask.constant * realRadius N := by
    unfold Mask.orbitScale realRadius
    rw [max_eq_right (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))]
  let D : Mask.Shapes q P (below R N) (Mask.constant * realRadius N) :=
    hs ▸ Mask.shapes q P N R
  refine missed_bound hr (zero_lt_one.trans_le Mask.one_constant)
    (Nat.succ_pos _) _ D.family D.no_root D.rep ?_
  intro a ha
  obtain ⟨hx,ho⟩ := Mask.mem_group.mp ha
  have hh := Mask.passes ho (D.rep _ ha)
  exact (unitTensors_iff hr (realRadius_pow24 N) hh.label).mpr
    ⟨mem_below.mpr ⟨Set.mem_univ _,(mem_below.mp hx).2⟩,hh.arch⟩


theorem missingRaw_limit_of_density (hk : Tendsto k atTop atTop) (q P : ℕ)
    {R : Set Label} {d : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun N => ((below R N).card : ℝ) / realRadius N ^ 16) atTop (𝓝 d)) :
    Tendsto (fun N => avg (below R N) (missingRaw k q P N)) atTop (𝓝 0) := by
  have hn : Tendsto (fun N => k N + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hk
  have ht := (tendsto_missCost (zero_lt_one.trans_le Mask.one_constant)
    realRadius_tends hn).div hm hd.ne'
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · refine Eventually.of_forall fun N => div_nonneg (Finset.sum_nonneg ?_) (by positivity)
    exact fun x _ => Finset.sum_nonneg fun o _ => (missing_mem _ _ _).1
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Pi.div_apply,div_div_div_cancel_right₀ (pow_pos (realRadius_pos hN) 16).ne']
    exact div_le_div_of_nonneg_right (missingRaw_bound k q P hN R) (by positivity)

theorem missingRaw_limit (hk : Tendsto k atTop atTop) (q P : ℕ) :
    Tendsto (fun N => avg (below Set.univ N) (missingRaw k q P N)) atTop (𝓝 0) := by
  apply missingRaw_limit_of_density _ hk q P (by norm_num : (0:ℝ) < 12)
  exact Frequency.tendsto_denominator.congr' (Eventually.of_forall fun N => by
    dsimp only
    rw [show realRadius N ^ 16 = (N : ℝ) ^ (2/3 : ℝ) by
      simpa only [Index,Fintype.card_prod,Fintype.card_fin] using realRadius_pow N])

theorem missingWeighted_bounds (q P N : ℕ) (x : Label) :
    0 ≤ missingWeighted k q P N x ∧ missingWeighted k q P N x ≤ missingRaw k q P N x := by
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (missing_mem _ _ _).1 ?_),
    Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (missing_mem _ _ _).1
      (UpperBound.Sieve.truncated_le _ _ _))⟩
  unfold Window.truncated
  positivity

theorem partition (q P N : ℕ) (x : Label) :
    (Mask.W q P x).retained P = occupied k q P N x + missingWeighted k q P N x := by
  unfold Window.retained occupied missingWeighted
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring


def weightedLoss (q P N : ℕ) := avg (unitFamily u N) (missingWeighted k q P N)

theorem weightedLoss_bounds (q P N : ℕ) :
    0 ≤ weightedLoss u k q P N ∧
    weightedLoss u k q P N ≤ avg (unitFamily u N) (missingRaw k q P N) := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => (missingWeighted_bounds _ _ _ _ _).1)
      (by positivity)
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun _ _ => (missingWeighted_bounds _ _ _ _ _).2) (by positivity)

theorem weightedLoss_small [NeZero m] (hk : Tendsto k atTop atTop) (q P : ℕ) :
    Tendsto (weightedLoss u k q P) atTop (𝓝 0) := by
  have h : Tendsto (fun N => avg (unitFamily u N) (missingRaw k q P N)) atTop (𝓝 0) := by
    have hp := NeZero.pos m
    apply missingRaw_limit_of_density _ hk q P (by positivity : (0:ℝ) < 12 * (1 / (m:ℝ)^4))
    simpa only [realGrid,Index,Fintype.card_prod,Fintype.card_fin,unitFamily]
      using realGrid_density u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (weightedLoss_bounds _ _ _ _ n).1)
    (fun n => (weightedLoss_bounds _ _ _ _ n).2)


theorem strict_orbits [NeZero m] (hw : Witnessed u)
    (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P) (hk : Tendsto k atTop atTop) :
    OrbitCount (tests u q) (latticeWeights u k) (weightedLoss u k q P) irreducibles P
      (fun N => avg (unitFamily u N) (fun x => (Mask.W q P x).retained P)) := by
  refine ⟨?_,fun N => (weightedLoss_bounds _ _ _ _ N).1,weightedLoss_small u k hk q P⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [← occupied_eq_strict u k hw hP hm hq hN]
  unfold weightedLoss avg
  rw [← add_div, ← Finset.sum_add_distrib]
  exact congrArg (fun t => t / ((unitFamily u N).card : ℝ))
    (Finset.sum_congr rfl fun x _ => partition k q P N x)

/-- For a fixed cutoff P above the modulus, the strict finite-prime
    average comes from the actual truncated orbit sum. -/
theorem strict_witness [NeZero m] [Fact q.Prime] (hw : Witnessed u)
    (hq : 101 ≤ q) (hd : q ∣ m) (hs : project q u ∈ Witness.splitGood q) (hm : m ≤ P)
    (ht : RealMass) (hc : PrimeCharts u q) (ha : AuxiliaryCharts) :
    WitnessInputs P (fun N => avg (unitFamily u N) (fun x => (Mask.W q P x).retained P)) := by
  have hqP := (Nat.le_of_dvd (NeZero.pos m) hd).trans hm
  exact lattice_witness hq hd hs hm ht hc ha
    (fun s hk => ⟨_,strict_orbits u s hw (by omega) hm hqP hk⟩)


#print axioms occupied_le_main
#print axioms missingRaw_limit
#print axioms strict_orbits
#print axioms strict_witness

end TwoMarked.Comparison.Tensor
