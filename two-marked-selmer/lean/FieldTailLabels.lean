import FieldTailMoment
import Division
import Moving

/-!
# Cubic fields attached to ordered labels

The same short equation may have many presentations by integral labels.
The same cubic field can in turn have many different generators. We
count the two fibres separately. The argument only uses representatives
of the fields actually occurring, so no prior finiteness theorem for
fields is implicit in the grouping.
-/

noncomputable section
open NumberField Finset TwoMarked.ClassBound TwoMarked.Division TwoMarked.Moving
open scoped Classical
namespace TwoMarked.FieldTail

def root (x : Label) (k : Cubic) (z : k.F) : Prop :=
  z^3 + (Division.coeff x).1 * z + (Division.coeff x).2 = 0 ∧ Algebra.adjoin ℚ ({z} : Set k.F) = ⊤

def carries (x : Label) (k : Cubic) : Prop := ∃ z : k.F, root x k z

lemma carries.map {x : Label} {k l : Cubic} (h : carries x k) (e : k.Isomorphic l) :
    carries x l := by
  obtain ⟨σ⟩ := e
  obtain ⟨z,hz,hg⟩ := h
  refine ⟨σ z,by simpa using congrArg σ hz,?_⟩
  have hl : Algebra.adjoin ℚ ({z} : Set k.F) ≤
      (Algebra.adjoin ℚ ({σ z} : Set l.F)).comap σ.toAlgHom := by
    refine Algebra.adjoin_le ?_
    rintro _ rfl
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  rw [hg] at hl
  apply top_unique
  intro y _
  obtain ⟨u,rfl⟩ := σ.surjective y
  exact hl (show u ∈ (⊤ : Subalgebra ℚ k.F) from trivial)

lemma not_rational {k : Cubic} {z : k.F} (hg : Algebra.adjoin ℚ ({z} : Set k.F) = ⊤)
    (q : ℚ) : algebraMap ℚ k.F q ≠ z := by
  intro h
  have hl : Algebra.adjoin ℚ ({z} : Set k.F) ≤ ⊥ := by
    apply Algebra.adjoin_le
    rintro _ rfl
    exact Algebra.mem_bot.mpr ⟨q,h⟩
  rw [hg] at hl
  have e : (⊥ : Subalgebra ℚ k.F).toSubmodule = ⊤ := by rw [top_unique hl]; rfl
  have b : Module.finrank ℚ (⊥ : Subalgebra ℚ k.F).toSubmodule = 1 :=
    Subalgebra.finrank_bot
  rw [e,finrank_top,k.degree] at b
  contradiction

theorem same_root {x y : Label} {k : Cubic} {z : k.F}
    (hx : root x k z) (hy : root y k z) : Division.coeff x = Division.coeff y := by
  have he : ((Division.coeff x).1 - ((Division.coeff y).1:k.F))*z =
      (Division.coeff y).2 - ((Division.coeff x).2:k.F) := by linear_combination hx.1 - hy.1
  have h : (Division.coeff x).1 = (Division.coeff y).1 := by
    by_contra h
    have hn : (Division.coeff x).1 - ((Division.coeff y).1:k.F) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    apply not_rational hx.2 (((Division.coeff y).2 - ((Division.coeff x).2 : ℚ)) / ((Division.coeff x).1 - ((Division.coeff y).1 : ℚ)))
    rw [map_div₀,map_sub,map_sub]
    simp only [map_intCast]
    rw [div_eq_iff hn,mul_comm z]
    exact he.symm
  rw [h,sub_self,zero_mul] at he
  exact Prod.ext h (by exact_mod_cast (sub_eq_zero.mp he.symm).symm)

lemma field_cover (T : Finset Label) (h : ∀ x ∈ T, ∃ k, carries x k) :
    ∃ S : Finset Cubic, (∀ k ∈ S, ∃ x ∈ T, carries x k) ∧
      (∀ k ∈ S, ∀ l ∈ S, k.Isomorphic l → k = l) ∧ (∀ x ∈ T, ∃ k ∈ S, carries x k) := by
  choose k hk using fun x : T => h x.val x.property
  obtain ⟨S,hS,sep,cov⟩ := representatives (univ.image k) Cubic.Isomorphic
    (fun _ => ⟨AlgEquiv.refl⟩) (fun _ _ e => ⟨e.some.symm⟩)
  refine ⟨S,?_,sep,?_⟩
  · intro l hl
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hS hl)
    exact ⟨_,x.property,hk x⟩
  · intro x hx
    obtain ⟨l,hl,e⟩ := cov (k ⟨x,hx⟩) (mem_image_of_mem k (mem_univ _))
    exact ⟨l,hl,(hk ⟨x,hx⟩).map e⟩

lemma sum_cover {ι κ : Type*} (T : Finset ι) (S : Finset κ) (R : ι → κ → Prop)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i ∈ T, ∃ j ∈ S, R i j) :
    ∑ i ∈ T, w i ≤ ∑ j ∈ S, ∑ i ∈ T with R i j, w i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,hj,hij⟩ := h i hi
  simpa only [ite_eq_left hij] using single_le_sum (s := S)
    (f := fun t => if R i t then w i else 0) (fun t _ => by split <;> simp [hw]) hj

def TraceBound (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (s : Finset (𝓞 K)) (X : ℝ), 0 ≤ X →
      (∀ z ∈ s, Algebra.trace ℤ (𝓞 K) z = 0 ∧ ∀ φ : K →+* ℂ, ‖φ (z:K)‖ ≤ X) →
      (s.card : ℝ) ≤ C * (1 + X * D K ^ (-1/6:ℝ) + X^2 * D K ^ (-1/2:ℝ))

/-- The arithmetic bounds used on the specified set of labels. -/
structure Estimates (T : Finset Label) (A H : ℝ) : Prop where
  covers : ∀ x ∈ T, ∃ k, carries x k
  disc : ∀ x ∈ T, ∀ k, carries x k → D k.F ≤ A * H^5
  trace : ∀ x ∈ T, ∀ k, carries x k → ∃ z : 𝓞 k.F, root x k (z:k.F) ∧
    Algebra.trace ℤ (𝓞 k.F) z = 0 ∧ ∀ φ : k.F →+* ℂ, ‖φ (z:k.F)‖ ≤ A * H^2
  weight_bound : ∀ x ∈ T, ∀ k, carries x k → weight x ≤ A * H ^ slack * (h₂ k.F : ℝ)
  multiplicity : ∀ x ∈ T, ∀ k, carries x k →
    ((T.filter fun y => Division.coeff y = Division.coeff x).card : ℝ) ≤ A * H ^ slack * (h₂ k.F : ℝ)
  pointwise : ∀ k : Cubic, (h₂ k.F : ℝ) ≤ A * D k.F ^ (0.2785:ℝ)

variable {T : Finset Label} {A H : ℝ}

lemma Estimates.one_poly (ht : Estimates T A H) (hA : 1 ≤ A) (hH : 1 ≤ H)
    (k : Cubic) (z : 𝓞 k.F) :
    ∑ x ∈ T with root x k (z:k.F), weight x ≤ (A * H ^ slack * (h₂ k.F : ℝ))^2 := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hh := lt_of_lt_of_le zero_lt_one hH
  let U := T.filter fun x => root x k (z:k.F)
  rcases eq_empty_or_nonempty U with h|⟨x,hx⟩
  · change ∑ x ∈ U, weight x ≤ _
    rw [h,sum_empty]
    positivity
  have e := mem_filter.mp hx
  have hs : U ⊆ T.filter fun y => Division.coeff y = Division.coeff x := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,same_root (mem_filter.mp hy).2 e.2⟩
  have hc : (U.card : ℝ) ≤ A * H ^ slack * (h₂ k.F : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (ht.multiplicity x e.1 k ⟨_,e.2⟩)
  calc
    _ ≤ ∑ _ ∈ U, A * H ^ slack * (h₂ k.F : ℝ) := sum_le_sum fun i hi =>
      ht.weight_bound i (mem_filter.mp hi).1 k ⟨_,(mem_filter.mp hi).2⟩
    _ = (U.card : ℝ) * (A * H ^ slack * (h₂ k.F : ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [pow_two]; gcongr

/-- Rounding D exponents upward against H using D ≤ A H⁵. -/
lemma scale_discr {d p r : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H) (hd : 0 < d)
    (hu : d ≤ A * H^5) (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 5*p ≤ r) :
    d^p ≤ A * H^r := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hh := lt_of_lt_of_le zero_lt_one hH
  calc
    _ ≤ (A * H^5)^p := Real.rpow_le_rpow hd.le hu hp
    _ = A^p * H^(5*p) := by
      rw [Real.mul_rpow ha.le (by positivity), Real.rpow_mul hh.le]
      norm_num
    _ ≤ A^(1:ℝ) * H^r :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA hp')
        (Real.rpow_le_rpow_of_exponent_le hH hr) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_one]

lemma trace_simplify {d : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H) (hd : 0 < d)
    (hu : d ≤ A * H^5) :
    1 + (A*H^2) * d ^ (-1/6:ℝ) + (A*H^2)^2 * d ^ (-1/2:ℝ) ≤
      3 * A^2 * H^4 * d ^ (-1/2:ℝ) := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hh := lt_of_lt_of_le zero_lt_one hH
  have hl := scale_discr (p := 1/2) (r := 4) hA hH hd hu (by norm_num) (by norm_num) (by norm_num)
  have hm := scale_discr (p := 1/3) (r := 2) hA hH hd hu (by norm_num) (by norm_num) (by norm_num)
  norm_num at hl hm
  apply le_of_mul_le_mul_right _ (by positivity : 0 < d ^ (1/2:ℝ))
  rw [add_mul, add_mul,one_mul, mul_assoc,mul_assoc ((A*H^2)^2),mul_assoc (3*A^2*H^4),
      ← Real.rpow_add hd,← Real.rpow_add hd]
  norm_num
  have ha' : A ≤ A^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ H^4), hl,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ A*H^2)]

/-- One field, counted over distinct trace-zero roots and then over
ordered labels above a short equation. -/
theorem Estimates.one_field (ht : Estimates T A H) (hA : 1 ≤ A) (hH : 1 ≤ H)
    {B : ℝ} (hB : 0 < B) (tr : TraceBound B)
    (k : Cubic) (hu : D k.F ≤ A * H^5) :
    ∑ x ∈ T with carries x k, weight x ≤
      3*B*A^6 * H ^ (4 + 2*slack + 1.4:ℝ) * ((h₂ k.F : ℝ) * D k.F ^ (-1/2:ℝ)) := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hh := lt_of_lt_of_le zero_lt_one hH
  have hd := lt_of_lt_of_le zero_lt_one (one_le_D k.F)
  let S := T.filter fun x => carries x k
  choose z hz htr he using fun x : S =>
    ht.trace x.val (mem_filter.mp x.property).1 k (mem_filter.mp x.property).2
  let Z := univ.image z
  have hcz := tr k.F k.degree Z (A*H^2) (by positivity) (by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact ⟨htr i,he i⟩)
  have hc : (Z.card : ℝ) ≤ B * (3*A^2*H^4*D k.F ^ (-1/2:ℝ)) :=
    hcz.trans (mul_le_mul_of_nonneg_left (trace_simplify hA hH hd hu) hB.le)
  have hp : (h₂ k.F : ℝ) ≤ A * (A * H ^ (1.4:ℝ)) := (ht.pointwise k).trans
    (mul_le_mul_of_nonneg_left (scale_discr hA hH hd hu
      (by norm_num) (by norm_num) (by norm_num)) ha.le)
  have cov : ∀ x ∈ S, ∃ y ∈ Z, root x k (y:k.F) :=
    fun x hx => ⟨z ⟨x,hx⟩,mem_image_of_mem z (mem_univ _),hz ⟨x,hx⟩⟩
  calc
    _ ≤ ∑ y ∈ Z, ∑ x ∈ S with root x k (y:k.F), weight x :=
      sum_cover S Z (fun x y => root x k (y:k.F)) weight (fun _ => by unfold weight; positivity) cov
    _ ≤ ∑ _ ∈ Z, (A * H ^ slack * (h₂ k.F : ℝ))^2 := by
      refine sum_le_sum fun y _ => le_trans ?_ (ht.one_poly hA hH k y)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
        (fun _ _ _ => by unfold weight; positivity)
    _ = (Z.card : ℝ) * (A * H ^ slack * (h₂ k.F : ℝ))^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (B * (3*A^2*H^4*D k.F ^ (-1/2:ℝ))) *
        ((A * H ^ slack)^2 * (A * (A * H ^ (1.4:ℝ)) * (h₂ k.F : ℝ))) := by
      rw [mul_pow, sq (h₂ k.F:ℝ)]
      gcongr
    _ = _ := by
      rw [Real.rpow_add hh,Real.rpow_add hh, mul_comm 2 slack, Real.rpow_mul hh.le slack]
      norm_num
      ring

end TwoMarked.FieldTail
