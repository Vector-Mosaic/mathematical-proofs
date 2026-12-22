import FieldTailClasses

/-!
# First moment with the inverse square root of the field discriminant

We apply the pencil estimate inside each bin of reduced basis lengths.
The product V of the three ideal lengths is comparable with √D. The
bound O(V²) for the number of classes in one bin becomes O(V) after
weighting. No separate count of fields, or dyadic sum over discriminants,
is needed.
-/

noncomputable section
open NumberField Finset TwoMarked.ClassBound
open scoped Classical
namespace TwoMarked.FieldTail

abbrev slack : ℝ := 1/100

/-- The finite list of possible rounded scales. -/
structure Scales (C H : ℝ) where
  B : Type
  [fin : Fintype B]
  nb : (Fintype.card B : ℝ) ≤ C * H ^ slack
  V : B → ℝ
  pos : ∀ b, 0 < V b
  upper : ∀ b, V b ≤ C * H ^ (5/2 : ℝ)
  shape : ∀ b, Shape C (V b ^ 2)

attribute [instance] Scales.fin

variable {C H : ℝ}

structure Presentation (s : Scales C H) (k : Cubic) (i : TwoClasses k.F) where
  idx : s.B
  data : IdealData i
  cost : s.V idx ≤ C * D k.F ^ (1/2:ℝ)
  bounds : Reduced data.frame (s.shape idx)

lemma weighted_bin (s : Scales C H) (hC : 0 < C) (hH : 0 < H)
    {ι : Type*} (T : Finset ι) (r : ι → Frame) (w : ι → ℝ) (bin : ι → s.B)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, (r i).Related (r j) → i = j)
    (hcost : ∀ i ∈ T, w i * s.V (bin i) ≤ C)
    (hfit : ∀ i ∈ T, Nonempty (Reduced (r i) (s.shape (bin i)))) :
    ∑ i ∈ T, w i ≤ 3^12 * C^10 * H ^ (5/2 + slack : ℝ) := by
  have h (b : s.B) :
      ∑ i ∈ T with bin i = b, w i ≤ 3^12 * C^9 * H ^ (5/2:ℝ) := by
    let U := T.filter (fun i => bin i = b)
    have hV := s.pos b
    have sub : U ⊆ T := filter_subset .. 
    have hu : (U.card : ℝ) ≤ 3^12 * C^7 * (s.V b ^ 2) := by
      apply frame_count (s.shape b) hC (by positivity) U r
        (fun i hi j hj => hsep i (sub hi) j (sub hj))
      intro i hi u hu
      have hi' := (mem_filter.mp hi).2
      obtain ⟨q⟩ := hfit i (sub hi)
      rw [hi'] at q
      exact q.in_box hu
    calc
      _ ≤ ∑ _ ∈ U, C / s.V b := by
        refine sum_le_sum fun i hi => (le_div_iff₀ hV).mpr ?_
        rw [← (mem_filter.mp hi).2]
        exact hcost i (sub hi)
      _ = (U.card : ℝ) * (C / s.V b) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (3^12 * C^7 * (s.V b ^ 2)) * (C / s.V b) := by gcongr
      _ = 3^12 * C^8 * s.V b := by field_simp
      _ ≤ 3^12 * C^8 * (C * H ^ (5/2:ℝ)) := by gcongr; exact s.upper _
      _ = _ := by ring
  rw [← sum_fiberwise_of_maps_to (fun i (_ : i ∈ T) => mem_univ (bin i)) w]
  calc
    _ ≤ ∑ _ : s.B, 3^12 * C^9 * H ^ (5/2:ℝ) := sum_le_sum fun b _ => h b
    _ = (Fintype.card s.B : ℝ) * (3^12 * C^9 * H ^ (5/2:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,card_univ]
    _ ≤ C * H ^ slack * (3^12 * C^9 * H ^ (5/2:ℝ)) := by gcongr; exact s.nb
    _ = _ := by rw [Real.rpow_add hH]; ring

/-- Geometric input for the first moment. The only objects requested
are reduced bases and their common scale bins. No restriction on the
number of fields or on the size of the class groups is assumed. -/
def Admits (A H : ℝ) (s : Scales C H) : Prop :=
  ∀ k : Cubic, D k.F ≤ A * H^5 → ∀ i : TwoClasses k.F, Nonempty (Presentation s k i)

theorem weighted_moment {A : ℝ} (s : Scales C H) (hC : 0 < C) (hH : 0 < H)
    (hs : Admits A H s) (S : Finset Cubic)
    (hD : ∀ k ∈ S, D k.F ≤ A * H^5)
    (hsep : ∀ k ∈ S, ∀ l ∈ S, k.Isomorphic l → k = l) :
    ∑ k ∈ S, (h₂ k.F : ℝ) * D k.F ^ (-1/2:ℝ) ≤
      3^13 * C^10 * H ^ (5/2 + slack : ℝ) := by
  let p (k : S) (i : TwoClasses k.val.F) : Presentation s k.val i :=
    Classical.choice (hs k.val (hD k.val k.property) i)
  choose T hT huniq using fun k : S => select_classes k.val (fun i => (p k i).data)
  let I := Σ k : S, TwoClasses k.val.F
  let r : I → Frame := fun z => (p z.1 z.2).data.frame
  let w : I → ℝ := fun z => D z.1.val.F ^ (-1/2:ℝ)
  let bin : I → s.B := fun z => (p z.1 z.2).idx
  have he : ∀ x ∈ univ.sigma T, ∀ y ∈ univ.sigma T, (r x).Related (r y) → x = y := by
    rintro ⟨k,i⟩ hi ⟨l,j⟩ hj hij
    have e : k = l := Subtype.ext (hsep _ k.property _ l.property ⟨hij.choose⟩)
    subst l
    rw [huniq k i (mem_sigma.mp hi).2 j (mem_sigma.mp hj).2 hij]
  have cost (z : I) (_ : z ∈ univ.sigma T) : w z * s.V (bin z) ≤ C := by
    have hd := lt_of_lt_of_le zero_lt_one (one_le_D z.1.val.F)
    calc
      _ ≤ D z.1.val.F ^ (-1/2:ℝ) * (C * D z.1.val.F ^ (1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left (p z.1 z.2).cost (by positivity)
      _ = C := by
        rw [mul_left_comm,← Real.rpow_add hd]
        norm_num
  have h := weighted_bin s hC hH (univ.sigma T) r w bin he cost
    (fun z _ => ⟨(p z.1 z.2).bounds⟩)
  calc
    _ = ∑ k : S, (h₂ k.val.F : ℝ) * D k.val.F ^ (-1/2:ℝ) := by
      rw [← S.sum_attach (fun k => (h₂ k.F : ℝ) * D k.F ^ (-1/2:ℝ))]
      rfl
    _ ≤ 3 * ∑ z ∈ univ.sigma T, w z := by
      rw [sum_sigma,mul_sum]
      refine sum_le_sum fun k _ => ?_
      change _ ≤ 3 * ∑ _ ∈ T k, D k.val.F ^ (-1/2:ℝ)
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      have hd := one_le_D k.val.F
      have hp := lt_of_lt_of_le zero_lt_one hd
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT k) (by positivity)
    _ ≤ 3 * (3^12 * C^10 * H ^ (5/2 + slack : ℝ)) := by gcongr
    _ = _ := by ring

end TwoMarked.FieldTail
