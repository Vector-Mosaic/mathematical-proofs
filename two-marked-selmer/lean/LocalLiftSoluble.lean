import RealCountQuarticRing
import QuarticGapAlgebra

/-! Solubility of the quartic cover over a local field, including residue
characteristic two. The topology is on the actual tensor coefficients. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit QuarticGap Filter Topology Metric

def Soluble {K : Type} [Field K] (B : Mat K) : Prop :=
  ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ IsSquare (eval (firstQuartic B) x y)

namespace Cover
variable {K : Type} [NontriviallyNormedField K]

lemma norm_unit {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : K, ‖(c*x,c*y)‖ = 1 := by
  have hx : (x,y) ≠ (0 : K × K) := fun h =>
    hxy.elim (fun hn => hn (congrArg Prod.fst h)) (fun hn => hn (congrArg Prod.snd h))
  have hp := norm_ne_zero_iff.mpr hx
  change max ‖x‖ ‖y‖ ≠ 0 at hp
  rcases le_total ‖x‖ ‖y‖ with h | h
  · refine ⟨y⁻¹,?_⟩
    rw [Prod.norm_def,norm_mul,norm_mul,←mul_max_of_nonneg _ _ (norm_nonneg _),norm_inv,
      max_eq_right h,inv_mul_cancel₀ (by rwa [max_eq_right h] at hp)]
  · refine ⟨x⁻¹,?_⟩
    rw [Prod.norm_def,norm_mul,norm_mul,←mul_max_of_nonneg _ _ (norm_nonneg _),norm_inv,
      max_eq_left h,inv_mul_cancel₀ (by rwa [max_eq_left h] at hp)]

lemma tensor_eval {X : Type} [TopologicalSpace X] {B : X → Mat K}
    {x y : X → K} (h : Continuous B) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => eval (firstQuartic (B z)) (x z) (y z)) := by
  obtain ⟨_,_,_,_,_⟩ := ContinuousQuartic.continuous_firstQuartic.comp h
  unfold eval
  fun_prop

variable [ProperSpace K] [IsAbsoluteValue (norm : K → ℝ)]

lemma square_closed : IsClosed {x : K | IsSquare x} := by
  have he : {x : K | IsSquare x} = Set.range (fun y : K => y^2) := by
    ext x
    simp [isSquare_iff_exists_sq,eq_comm]
  rw [he]
  exact (isClosedMap_pow K 2).isClosed_range

lemma soluble_closed : IsClosed {B : Mat K | Soluble B} := by
  let S := sphere (0 : K × K) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (z : Mat K × S) := eval (firstQuartic z.1) z.2.val.1 z.2.val.2
  have hf : Continuous f :=
    tensor_eval continuous_fst continuous_snd.subtype_val.fst continuous_snd.subtype_val.snd
  have heq : {B : Mat K | Soluble B} = Prod.fst '' (f ⁻¹' {v | IsSquare v}) := by
    ext B
    constructor
    · rintro ⟨x,y,hx,hxy⟩
      obtain ⟨c,hc⟩ := norm_unit hx
      have hs : (c*x,c*y) ∈ S := mem_sphere_zero_iff_norm.mpr hc
      refine ⟨(B,⟨_,hs⟩),?_,rfl⟩
      change IsSquare (eval (firstQuartic B) (c*x) (c*y))
      rw [eval_scale]
      exact IsSquare.mul (show IsSquare (c^4) from ⟨c^2,by ring⟩) hxy
    · rintro ⟨⟨B,⟨⟨x,y⟩,hS⟩⟩,h,rfl⟩
      refine ⟨x,y,?_,h⟩
      by_contra! he
      have hs := mem_sphere_zero_iff_norm.mp hS
      rw [he.1,he.2,show ((0:K),(0:K)) = (0:K × K) from rfl,norm_zero] at hs
      exact zero_ne_one hs
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (square_closed.preimage hf)

variable [CharZero K]

omit [IsAbsoluteValue (norm : K → ℝ)] in
lemma open_squares {u : K} (hu : u ≠ 0) (h : IsSquare u) :
    ∀ᶠ v in 𝓝 u, IsSquare v := by
  obtain ⟨z,rfl⟩ := (isSquare_iff_exists_sq _).mp h
  have hd : HasStrictDerivAt (fun v : K => v^2) (2*z) z := by
    simpa using (hasStrictDerivAt_id z).fun_pow 2
  have hn : 2*z ≠ 0 := mul_ne_zero (by norm_num) (mt sq_eq_zero_iff.mpr hu)
  rw [← hd.map_nhds_eq hn]
  exact eventually_map.mpr (Eventually.of_forall fun x =>
    (isSquare_iff_exists_sq _).mpr ⟨x,rfl⟩)

omit [IsAbsoluteValue (norm : K → ℝ)] [CharZero K] in
lemma square_near {f : Q K} (h : disc f ≠ 0) (h₀ : eval f 1 0 = 0) :
    ∃ z, eval f 1 z ≠ 0 ∧ IsSquare (eval f 1 z) := by
  have ha : f.a = 0 := by simpa [eval] using h₀
  have hb : f.b ≠ 0 := by
    intro he
    exact h (by simp [disc,ha,he])
  have hd : HasStrictDerivAt (fun z => eval f 1 z) f.b 0 := by
    simp only [eval,one_pow,mul_one]
    convert (((((hasStrictDerivAt_const (0:K) f.a).add ((hasStrictDerivAt_id (0:K)).const_mul f.b)).add
      (((hasStrictDerivAt_id (0:K)).fun_pow 2).const_mul f.c)).add
      (((hasStrictDerivAt_id (0:K)).fun_pow 3).const_mul f.d)).add
      (((hasStrictDerivAt_id (0:K)).fun_pow 4).const_mul f.e)) using 1
    all_goals first | rfl | norm_num
  have hr : Set.range (fun z => eval f 1 z) ∈ 𝓝 (0:K) := by
    rw [←h₀,←hd.map_nhds_eq hb]
    exact range_mem_map
  have ht : Tendsto (fun z : K => z^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Pi.pow_def] using (continuous_id.pow (2:ℕ) : Continuous (fun z : K => id z ^ 2)).continuousWithinAt
      (x := (0:K)) (s := {(0:K)}ᶜ) |>.tendsto
  obtain ⟨w,hw,⟨z,hz⟩⟩ := (eventually_mem_nhdsWithin.and (ht.eventually
    (show ∀ᶠ z in 𝓝 (0:K), z ∈ Set.range (fun z => eval f 1 z) from hr))).exists
  have hw0 : w ≠ 0 := hw
  change eval f 1 z = w^2 at hz
  exact ⟨z,by rw [hz];exact pow_ne_zero 2 hw0,(isSquare_iff_exists_sq _).mpr ⟨w,hz⟩⟩

omit [IsAbsoluteValue (norm : K → ℝ)] in
lemma root_chart {f : Q K} (h : disc f ≠ 0) {x y : K} (hx : x ≠ 0)
    (hz : eval f x y = 0) : ∃ z, eval f 1 z ≠ 0 ∧ IsSquare (eval f 1 z) := by
  have h' : disc (shear f (y/x)) ≠ 0 := by rwa [shear_disc]
  have he : eval (shear f (y/x)) 1 0 = 0 := by
    rw [shear_eval,zero_add,mul_one,show eval f 1 (y/x) = x⁻¹^4 * eval f x y by
      rw [← eval_scale,inv_mul_cancel₀ hx,div_eq_mul_inv,mul_comm y],hz,mul_zero]
  obtain ⟨z,hn,hs⟩ := square_near h' he
  rw [shear_eval,mul_one] at hn hs
  exact ⟨_,hn,hs⟩

omit [IsAbsoluteValue (norm : K → ℝ)] in
lemma nonzero_direction {B : Mat K} (hd : disc (firstQuartic B) ≠ 0) (h : Soluble B) :
    ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ eval (firstQuartic B) x y ≠ 0 ∧ IsSquare (eval (firstQuartic B) x y) := by
  obtain ⟨x,y,hxy,hs⟩ := h
  by_cases hz : eval (firstQuartic B) x y = 0
  · rcases hxy with hx | hy
    · obtain ⟨z,hz'⟩ := root_chart hd hx hz
      exact ⟨1,z,Or.inl one_ne_zero,hz'⟩
    · rw [← flip_disc] at hd
      rw [← flip_eval] at hz
      obtain ⟨z,hz'⟩ := root_chart hd hy hz
      exact ⟨z,1,Or.inr one_ne_zero,by simpa only [flip_eval] using hz'⟩
  exact ⟨x,y,hxy,hz,hs⟩

theorem soluble_eventually {B : Mat K} (h : disc (firstQuartic B) ≠ 0) :
    ∀ᶠ B' in 𝓝 B, Soluble B' ↔ Soluble B := by
  by_cases hs : Soluble B
  · obtain ⟨x,y,hxy,hn,hq⟩ := nonzero_direction h hs
    have hc := tensor_eval (continuous_id (X:=Mat K))
      (continuous_const (y:=x)) (continuous_const (y:=y))
    filter_upwards [hc.continuousAt.tendsto.eventually (open_squares hn hq)] with B' he
    exact iff_of_true ⟨x,y,hxy,he⟩ hs
  · filter_upwards [soluble_closed.isOpen_compl.eventually_mem hs] with B' h'
    exact iff_of_false h' hs

end Cover

theorem padic_soluble_eventually {p : ℕ} [Fact p.Prime] {B : Mat ℚ_[p]}
    (h : disc (firstQuartic B) ≠ 0) : ∀ᶠ B' in 𝓝 B, Soluble B' ↔ Soluble B :=
  Cover.soluble_eventually h

end TwoMarked.LocalLift

#print axioms TwoMarked.LocalLift.padic_soluble_eventually
