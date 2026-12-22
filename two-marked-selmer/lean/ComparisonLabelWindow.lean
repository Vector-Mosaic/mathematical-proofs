import ComparisonLabelCutoff
import GlueSound
import MaskReduction

/-! # The diagonal weight is the weight of the retained integral orbit

The input here is an actual integral matrix. No passage to a rational
class is made in summing its finite-prime multiplicities. The implication
from positive weight to a retained orbit also uses the real solubility
and irreducibility conditions imposed outside the finite-place test. -/

noncomputable section
open scoped Classical
namespace TwoMarked.Comparison.Tensor
open Coverage LocalLift Glue

def integralMat (z : Index → ℤ) : Orbit.Mat ℤ := Matrix.of fun i j => z (i,j)

def intGrid : (Index → ℤ) ≃ Orbit.Mat ℤ where
  toFun := integralMat
  invFun B t := B t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {m : ℕ} {u : Quad m} {q P : ℕ} {z : Index → ℤ} {x : Label}

theorem rationalize_grid (z : Index → ℤ) : rationalize (integralMat z) = ratMat z := rfl

theorem grid_atPlace (z : Index → ℤ) (p : Nat.Primes) :
    padicMatrix (fun i => (z i : ℤ_[p.val])) = atPlace (ratMat z) p := by
  rw [diagonal_matrix]
  rfl

theorem grid_regular (z : Index → ℤ) (p : Nat.Primes) :
    regular (fun i => (z i : ℤ_[p.val])) ↔ Glue.D (integralMat z) ≠ 0 := by
  unfold regular
  rw [grid_atPlace]
  change QuarticGap.disc (QuarticGap.quarticOf (atPlace (rationalize (integralMat z)) p) 0) ≠ 0 ↔ _
  rw [disc_atPlace,Int.cast_ne_zero]

theorem eval_ne_zero_iff (u : Quad m) (q : ℕ) (z : Index → ℤ) (p : Nat.Primes) :
    eval (tests u q) p.val z ≠ 0 ↔
      Glue.D (integralMat z) ≠ 0 ∧
      (fun i => (z i : ℤ_[p.val])) ∈ labelMask u p.val ∧
      Soluble (atPlace (ratMat z) p) ∧ (p.val = q → HasRoot (atPlace (ratMat z) p)) := by
  rw [eval_prime,weight_ne_zero,grid_regular,grid_atPlace]

theorem atCut_prime (hz : atCut (tests u q) P z ≠ 0) (p : Nat.Primes) (hp : p.val ≤ P) :
    eval (tests u q) p.val z ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hz _ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hp,p.property⟩)

theorem eval_eq_weight {p : Nat.Primes} (h : eval (tests u q) p.val z ≠ 0) :
    eval (tests u q) p.val z = localWeight (integralMat z) p.val := by
  rw [eval_prime] at h ⊢
  have he := (weight_ne_zero u q p.val _).mp h
  change finiteWeight (labelMask u p.val) (accept q p.val) _ = _
  unfold finiteWeight
  split
  case isFalse hn => exact (hn he).elim
  rw [one_div,grid_atPlace,← rationalize_grid,int_atPlace,
    localWeight,dite_eq_left p.property]
  simp only [Nat.card_coe_set_eq]

theorem atCut_weight (hz : atCut (tests u q) P z ≠ 0) :
    atCut (tests u q) P z = ∏ p ∈ (P+1).primesBelow,localWeight (integralMat z) p := by
  refine Finset.prod_congr rfl (fun a ha => ?_)
  obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp ha
  exact eval_eq_weight (atCut_prime hz ⟨a,hp⟩ (Nat.le_of_lt_succ hl))


/-- A labelled tensor is tested at every prime through P.
The auxiliary root condition is imposed at q when q is a prime. -/
theorem atCut_of_passes (hu : Frequency.residue m x = u) (hd : (model x).Δ ≠ 0)
    (hx : Mask.Passes q P x (ratMat z)) : atCut (tests u q) P z ≠ 0 := by
  have hl : HasLabel z x := hx.label
  have hD : Glue.D (integralMat z) ≠ 0 := by
    rw [Mask.int_disc (A:=integralMat z) (x:=x) hx.label]
    exact mul_ne_zero (by norm_num) hd
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  obtain ⟨hle,hh⟩ := Nat.mem_primesBelow.mp hp
  have : Fact p.Prime := ⟨hh⟩
  apply (eval_ne_zero_iff u q z ⟨p,hh⟩).mpr
  refine ⟨hD,(diagonal_prime u p z hl).mpr ?_,hx.finite _ (Nat.le_of_lt_succ hle),hx.strict _⟩
  rw [← hu]
  exact (project_int (Nat.ordProj_dvd m p) _ _ _ _).symm

theorem atCut_eq_passes (hu : Frequency.residue m x = u) (hd : (model x).Δ ≠ 0)
    (hx : Mask.Passes q P x (ratMat z)) :
    atCut (tests u q) P z = (Mask.W q P x).truncated P (integralOrbit (integralMat z)) := by
  rw [atCut_weight (atCut_of_passes hu hd hx), Mask.W, window_truncated_mk]
  rw [Mask.int_disc (A:=integralMat z) (x:=x) hx.label]
  exact mul_ne_zero (by norm_num) hd

theorem atCut_eq_window (hu : Frequency.residue m x = u)
    (ho : integralOrbit (integralMat z) ∈ (Mask.W q P x).raw) :
    atCut (tests u q) P z = (Mask.W q P x).truncated P (integralOrbit (integralMat z)) :=
  atCut_eq_passes hu (Mask.member ho).1.1 (Mask.passes ho rfl)

variable [NeZero m]

theorem passes_of_atCut (hP : 3 ≤ P) (hm : m ≤ P) (hq : q ≤ P)
    (hz : atCut (tests u q) P z ≠ 0)
    (hi : Orbit.Irreducible (ratMat z)) (ha : Soluble (Mask.real (ratMat z))) :
    ∃ x, Frequency.residue m x = u ∧ Mask.Passes q P x (ratMat z) ∧ (model x).Δ ≠ 0 := by
  obtain ⟨x,hx,hu⟩ := label_of_atCut u q hP hm z hz
  have hl : Orbit.label (rationalize (integralMat z)) = Projection.scaled 4 x := hx
  have he (p : Nat.Primes) (hp : p.val ≤ P) :=
    (eval_ne_zero_iff u q z p).mp (atCut_prime hz p hp)
  refine ⟨x,hu,⟨hl,hi,ha,fun p hp => (he p hp).2.2.1,
    fun p hp => (he p (hp.trans_le hq)).2.2.2 hp⟩,?_⟩
  have hD := (he ⟨2,Nat.prime_two⟩ (show 2 ≤ P by omega)).1
  rw [Mask.int_disc hl] at hD
  exact (mul_ne_zero_iff.mp hD).2

#print axioms atCut_eq_window
#print axioms passes_of_atCut

end TwoMarked.Comparison.Tensor
