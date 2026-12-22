import ComparisonAdelicGrid
import ComparisonLabelCutoff
import DescentStrictOrbit
import Mask

/-! Strict and auxiliary tests on actual diagonal integral tensors. -/

noncomputable section
open Filter Topology MeasureTheory
open scoped Classical ENNReal TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor

attribute [local instance] Place.top Place.meas Place.single Place.prob

open Selmer.Descent Coverage

variable {m P p q : ℕ}

/-- A first root at q excludes every other rational slot by the split
    test. A missing first root at any auxiliary place excludes the
    remaining possibility. Undo the dilation before using descent. -/
theorem irred_of_roots [Fact q.Prime] [Fact p.Prime]
    (hq : 101 ≤ q) {x : Label} (hx : Frequency.residue q x ∈ Witness.splitGood q)
    {B : Orbit.Mat ℚ} (hl : Orbit.label B = Orbit.dilate 4 (Selmer.Descent.data ℚ x))
    (hr : LocalLift.HasRoot ((algebraMap ℚ ℚ_[q]).mapMatrix B))
    (hn : ¬ LocalLift.HasRoot ((algebraMap ℚ ℚ_[p]).mapMatrix B)) :
    Orbit.Irreducible B := by
  let C := (2 : ℚ)⁻¹ • B
  have he : B = (2 : ℚ) • C := (smul_inv_smul₀ (by norm_num) B).symm
  rw [he,Mask.irred_scale (by norm_num)]
  rw [he,Mask.label_scale] at hl
  rw [he,Mask.scale_map,Mask.root_scale (by norm_num)] at hr hn
  have hc : Orbit.label C = Selmer.Descent.data ℚ x := by
    simp only [Orbit.dilate, Prod.mk.injEq] at hl
    norm_num at hl
    exact Prod.ext hl.1 (Prod.ext hl.2.1 (Prod.ext hl.2.2.1 hl.2.2.2))

  refine Orbit.strict_irreducible hq hx hc ?_ ?_
  · have hs := label_coeff ℚ_[q] hc
    exact (Orbit.zero_iff_root hs (delta ℚ_[q] (split_smooth hq hx))
      (separate ℚ_[q] (split_sep hq hx))).mpr ((first_root _).mpr hr)
  · intro h
    obtain ⟨hd,hm⟩ := Orbit.split_regular hq hx
    exact hn ((first_root _).mp (((Orbit.zero_iff_root hc hd hm).mp h).map
      (algebraMap ℚ ℚ_[p])))

def irreducibles (_N : ℕ) : Set (Index → ℤ) := {z | Orbit.Irreducible (ratMat z)}

variable {u : Quad m} [NeZero m]

theorem hit_forces [qprime : Fact q.Prime] [pprime : Fact p.Prime] (hq : 101 ≤ q)
    (hd : q ∣ m) (hs : project q u ∈ Witness.splitGood q) (hm : m ≤ P)
    {z : Index → ℤ} (ha : atCut (tests u q) P z ≠ 0) (hh : hits (tests u q) p z) :
    Orbit.Irreducible (ratMat z) := by
  have hqP := (Nat.le_of_dvd (NeZero.pos m) hd).trans hm
  obtain ⟨x,hx,hres⟩ := label_of_atCut u q (by omega) hm z ha
  have eq : project q (Frequency.residue m x) = Frequency.residue q x :=
    project_int hd _ _ _ _
  rw [hres] at eq
  rw [eq] at hs
  refine irred_of_roots (p := p) hq hs hx ?_ ?_
  · have h := Finset.prod_ne_zero_iff.mp ha q
      (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hqP,qprime.out⟩)
    rw [eval_prime] at h
    rw [← diagonal_matrix]
    exact ((weight_ne_zero u q q _).mp h).2.2.2 rfl
  · rw [← diagonal_matrix]
    exact ((hit_prime _ _).mp hh).2


/-- Both local mass statements use the actual padic tensor spaces, the
    latter only for the split witness and outside all fixed primes. -/
def PrimeCharts (u : Quad m) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    Charts (PadicBox.μ p Index) (tests u q p).weight (tests u q p).density q p

def AuxiliaryCharts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 101 ≤ p →
    SplitCharts (PadicBox.μ p Index) (LocalLift.finiteWeight (splitMask p) Not) p

theorem hit_input [Fact q.Prime] (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) (hm : m ≤ P)
    (ha : AuxiliaryCharts) (W : Weights Index) :
    HitInput (tests u q) W P irreducibles P := by
  have hqP := (Nat.le_of_dvd (NeZero.pos m) hd).trans hm
  refine ⟨le_rfl,by omega,fun p _ _ => valid_hit u q p,?_,?_⟩
  · intro p _ hp
    rw [hit_weight_away u q p (by omega) (fun d =>
      hp.not_ge ((Nat.le_of_dvd (NeZero.pos m) d).trans hm)) (by omega)]
    exact ha p (by omega)
  · intro N z _ h p hp _ hh
    let : Fact p.Prime := ⟨hp⟩
    exact hit_forces hq hd hs hm h.ne' hh


variable {k : ℕ → ℕ} {cusp f : ℕ → ℝ}

/-- The specific Body used by the strict sieve. -/
def sieveBody (u : Quad m) (q P : ℕ) (k : ℕ → ℕ) (cusp : ℕ → ℝ) :=
  body (tests u q) (latticeWeights u k) P P cusp irreducibles

theorem sieveBody_sound [hq' : Fact q.Prime] (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) (hm : m ≤ P) (ht : RealMass)
    (hc : PrimeCharts u q) (ha : AuxiliaryCharts)
    (hk : GoodCut (realGrid u) (labelDensity (tests u q) P) k)
    (he : OrbitCount (tests u q) (latticeWeights u k) cusp irreducibles P f) :
    (sieveBody u q P k cusp).Sound P f := by
  have hqP := (Nat.le_of_dvd (NeZero.pos m) hd).trans hm
  exact diagonal_body _ P _ _ (local_of_charts u q (by omega) hm hc)
    hq'.out hqP (tests_sound u ht q hm) (realGrid_nonneg u) hk (hit_input hq hd hs hm ha _) he

/-- No convergence input for the moving finite sieve. The supplied
    identity concerns the partition into a main sum and a negligible
    cusp for the real windows. -/
theorem lattice_witness [Fact q.Prime] (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) (hm : m ≤ P) (ht : RealMass)
    (hc : PrimeCharts u q) (ha : AuxiliaryCharts)
    (he : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∃ c, OrbitCount (tests u q) (latticeWeights u k) c irreducibles P f) :
    WitnessInputs P f := by
  obtain ⟨s,hg,_,_,hk⟩ := lattice_diagonal u ht tendsto_id
  obtain ⟨c,he'⟩ := he s hg
  exact ⟨_,_,_,_,sieveBody_sound hq hd hs hm ht hc ha (hk q P hm) he'⟩


/-- The unrestricted family is a single residue class modulo 1. -/
theorem unitFamily_one (N : ℕ) :
    Exhaust.unitFamily (0 : Quad 1) N = below Set.univ N := by
  ext x
  simp [mem_below,Exhaust.cut,Subsingleton.elim (Exhaust.red 1 x) (0 : Quad 1)]

theorem lattice_upper (ht : RealMass) (hc : PrimeCharts (0 : Quad 1) 0) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Monotone k ∧ ∀ P : ℕ, 3 ≤ P →
      FixedCounts (mainTotal (tests (0 : Quad 1) 0) (latticeWeights (0 : Quad 1) k) P)
        (4 * volume P) := by
  obtain ⟨s,hg,_,hmono,hk⟩ := lattice_diagonal (0 : Quad 1) ht tendsto_id
  refine ⟨s,hg,hmono monotone_id,fun P hp => ?_⟩
  have hm : 1 ≤ P := by omega
  exact diagonal_unrestricted _ (local_of_charts _ 0 hp hm hc)
    (tests_sound _ ht 0 hm) (realGrid_nonneg _) (hk 0 P hm) (Eventually.of_forall fun _ => rfl)

#print axioms irred_of_roots
#print axioms hit_forces
#print axioms sieveBody_sound
#print axioms lattice_witness
#print axioms lattice_upper

end TwoMarked.Comparison.Tensor
