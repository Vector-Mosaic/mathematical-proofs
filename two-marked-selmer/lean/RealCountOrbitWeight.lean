import RealCountGrid
import RealCountBounded
import GlueInvariant

/-! # Exact normalization on a rationally free integral orbit -/
open Finset
open scoped Matrix.Norms.Elementwise Classical
noncomputable section
namespace TwoMarked.RealCount
open Orbit Glue Covolume

abbrev ZPoint := (Fin 4 × Fin 4) → ℤ
abbrev tensor := LocalLift.matrixOf (RingHom.id ℤ)
def point (B : Mat ℤ) : ZPoint := fun i => B i.1 i.2

@[simp] theorem tensor_point (B : Mat ℤ) : tensor (point B) = B := rfl
@[simp] theorem point_tensor (z : ZPoint) : point (tensor z) = z := rfl

def normalize (R : ℝ) (B : Mat ℤ) := R⁻¹ • realMat B
def scaled (R : ℝ) (z : ZPoint) : GridPoint := fun i => z i / R

theorem scaled_eq (R : ℝ) (z : ZPoint) :
    unflatten (scaled R z) = normalize R (tensor z) := by
  ext i j
  change (z (i,j) : ℝ) / R = R⁻¹ * ↑(z (i,j))
  rw [div_eq_inv_mul]

variable {R : ℝ}

theorem normalize_injective (hR : R ≠ 0) : Function.Injective (normalize R) := by
  intro A B he
  ext i j
  have hh := congrArg (fun M : Mat ℝ => M i j) he
  change R⁻¹ * (A i j : ℝ) = R⁻¹ * (B i j : ℝ) at hh
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ (inv_ne_zero hR) hh)

theorem normalize_action (R : ℝ) (g : G' ℤ) (A : Mat ℤ) :
    normalize R (g • A) = g • normalize R A := by
  have hact : realMat (g • A) = g • realMat A := G'.map_smul (algebraMap ℤ ℝ) g A
  rw [normalize,hact,normalize,lift_smul,lift_smul]
  simp only [transform,Matrix.mul_smul,Matrix.smul_mul]

lemma lifts_free {B : Mat ℤ} (hf : Glue.Free (forget (integralOrbit B))) (hR : R ≠ 0)
    (g : G' ℤ) : g • normalize R B = normalize R B ↔ project g = 1 := by
  have ht := (free_of (q := forget (integralOrbit B)) (B := rationalize B) rfl).mp hf
  rw [← normalize_action,(normalize_injective hR).eq_iff,← project_smul]
  constructor
  · intro h
    apply G.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    rw [map_one]
    apply ht
    rw [rationalize,← G.map_smul,h]
  · intro h
    rw [h,one_smul]

lemma eight_lifts {B : Mat ℤ} (hf : Glue.Free (forget (integralOrbit B))) (hR : R ≠ 0) :
    {g : G' ℤ | g • normalize R B = normalize R B}.ncard = 8 := by
  simp only [lifts_free hf hR]
  rw [← Nat.card_coe_set_eq]
  exact integer_lifts 1


/-- The points of one integral orbit retained at this height and box size. -/
def members (R : ℝ) (n : ℕ) (o : IntegralOrbit) : Finset ZPoint :=
  (Icc (fun _ => -⌊n * R⌋) (fun _ => ⌊n * R⌋)).filter
    (fun z => integralOrbit (tensor z) = o ∧ normalize R (tensor z) ∈ cutoff unitTensors n)

theorem mem_members (hR : 0 < R) {z : ZPoint} {n : ℕ} {o : IntegralOrbit} :
    z ∈ members R n o ↔ integralOrbit (tensor z) = o ∧
      normalize R (tensor z) ∈ cutoff unitTensors n := by
  rw [members,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  have hnorm : ‖scaled R z‖ ≤ (n : ℝ) := by
    rw [← norm_unflatten, scaled_eq]
    exact h.2.2
  have hi (i : Fin 4 × Fin 4) : |z i| ≤ ⌊(n:ℝ)*R⌋ := by
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    have ht := (norm_le_pi_norm _ i).trans hnorm
    rw [scaled,Real.norm_eq_abs,abs_div,abs_of_pos hR] at ht
    exact (div_le_iff₀ hR).mp ht
  exact mem_Icc.mpr ⟨fun i => (abs_le.mp (hi i)).1,fun i => (abs_le.mp (hi i)).2⟩

theorem normalized_inj (hR : R ≠ 0) :
    Function.Injective (fun z : ZPoint => normalize R (tensor z)) := by
  intro z w h
  exact congrArg point ((normalize_injective hR) h)

lemma image_members (hR : 0 < R) (n : ℕ) (o : IntegralOrbit) (y : Mat ℝ) :
    y ∈ (members R n o).image (fun z => normalize R (tensor z)) ↔
      y ∈ cutoff unitTensors n ∧ ∃ g : G' ℤ, g • normalize R o.out = y := by
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨he,hm⟩ := (mem_members hR).mp hz
    obtain ⟨u,hu⟩ := integralOrbit_eq.mp (he.trans (integralOrbit_out o).symm)
    obtain ⟨g,rfl⟩ := project_surjective u
    exact ⟨hm,g,by rw [← normalize_action,← project_smul, hu]⟩
  · rintro ⟨hm,g,rfl⟩
    rw [← normalize_action] at hm ⊢
    have he := ((integralOrbit_eq (A := g • o.out) (A' := o.out)).mpr ⟨project g,rfl⟩).trans (integralOrbit_out o)
    exact ⟨point (g • o.out), (mem_members hR).mpr ⟨he,hm⟩, rfl⟩


theorem one_orbit (hR : 0 < R) (n : ℕ) (o : IntegralOrbit)
    (hf : Glue.Free (forget o)) (h : (members R n o).Nonempty) :
    ∑ z ∈ members R n o, gridWeight n (scaled R z) = 1 := by
  have ho : Glue.Free (forget (integralOrbit o.out)) := by rwa [integralOrbit_out]
  have he := sum_distinct_weight (G' ℤ) (cutoff unitTensors n) (normalize R o.out)
    ((members R n o).image (fun z => normalize R (tensor z))) (h.image _)
    (image_members hR n o)
  rw [sum_image (normalized_inj hR.ne').injOn,eight_lifts ho hR.ne'] at he
  simp only [gridWeight,scaled_eq,← mul_sum,he]
  norm_num

theorem sum_orbit (hR : 0 < R) (n : ℕ) (o : IntegralOrbit)
    (hf : Glue.Free (forget o)) :
    ∑ z ∈ members R n o, gridWeight n (scaled R z) =
      if (members R n o).Nonempty then 1 else 0 := by
  split
  · exact one_orbit hR n o hf ‹_›
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem gridWeight_eq_zero {z : ZPoint} (hR : 0 < R) {n : ℕ}
    (h : z ∉ members R n (integralOrbit (tensor z))) :
    gridWeight n (scaled R z) = 0 := by
  have he : normalize R (tensor z) ∉ cutoff unitTensors n :=
    fun he => h ((mem_members hR).mpr ⟨rfl,he⟩)
  rw [gridWeight,scaled_eq,weight_vanish _ he,mul_zero]


/-- Summing an arbitrary per-orbit weight by its lattice points.
The occupied-orbit test is the only effect of the archimedean cutoff. -/
theorem sum_free_family {X : Type} (hR : 0 < R) (n : ℕ)
    (S : Finset X) (o : X → IntegralOrbit) (ho : Set.InjOn o ↑S)
    (hf : ∀ x ∈ S, Glue.Free (forget (o x)))
    (f : ZPoint → ℝ) (w : X → ℝ)
    (hzero : ∀ z, f z ≠ 0 → ∃ x ∈ S, z ∈ members R n (o x))
    (he : ∀ x ∈ S, ∀ z ∈ members R n (o x), f z = gridWeight n (scaled R z) * w x) :
    ∑' z, f z = ∑ x ∈ S, if (members R n (o x)).Nonempty then w x else 0 := by
  let T (x : X) := members R n (o x)
  have hd : (S : Set X).PairwiseDisjoint T := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro z hzx hzy
    exact hne (ho hx hy (((mem_members hR).mp hzx).1.symm.trans ((mem_members hR).mp hzy).1))
  have hs : ∀ z ∉ S.biUnion T, f z = 0 := by
    intro z hz
    by_contra h
    exact hz (mem_biUnion.mpr (hzero z h))
  rw [tsum_eq_sum hs,sum_biUnion hd]
  apply sum_congr rfl
  intro x hx
  rw [sum_congr rfl (he x hx), ← sum_mul, sum_orbit hR n _ (hf x hx)]
  split <;> simp

end TwoMarked.RealCount
