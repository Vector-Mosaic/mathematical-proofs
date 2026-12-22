import LocalLiftSoluble

/-! Existence of a projective root in the first slot is a locally constant
test on regular tensors. This includes the strict and complementary
conditions at the auxiliary prime. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit QuarticGap Filter Topology Metric

def HasRoot {K : Type} [Field K] (B : Mat K) : Prop :=
  ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ eval (firstQuartic B) x y = 0

lemma HasRoot.soluble {K : Type} [Field K] {B : Mat K} (h : HasRoot B) : Soluble B := by
  obtain ⟨x,y,hxy,he⟩ := h
  exact ⟨x,y,hxy,by rw [he];exact ⟨0,by simp⟩⟩

namespace Cover
variable {K : Type} [NontriviallyNormedField K]

def polynomial (v : K × Data K) : K × Data K :=
  (v.1*(v.2.1 + v.1*(v.2.2.1 + v.1*(v.2.2.2.1 + v.1*v.2.2.2.2))),v.2)

def input (f : Q K) : K × Data K := (-f.a,f.b,f.c,f.d,f.e)

theorem open_family [CompleteSpace K] {f : Q K} (ha : f.a = 0) (hb : f.b ≠ 0) :
    Set.range (polynomial (K:=K)) ∈ 𝓝 (input f) := by
  let v := input f
  have h1 := hasStrictFDerivAt_fst (𝕜:=K) (p:=v)
  have h2 := hasStrictFDerivAt_snd (𝕜:=K) (p:=v)
  have h3 := (h1.mul (h2.fst.add (h1.mul (h2.snd.fst.add
    (h1.mul (h2.snd.snd.fst.add (h1.mul h2.snd.snd.snd))))))).prodMk h2
  change HasStrictFDerivAt polynomial _ v at h3
  have he : polynomial v = input f := by simp [polynomial,v,input,ha]
  rw [←he,←h3.map_nhds_eq_of_surj]
  · exact range_mem_map
  · apply LinearMap.range_eq_top.mpr
    rintro ⟨u,w⟩
    refine ⟨(u/f.b,w),Prod.ext ?_ rfl⟩
    simp [v,input,ha,mul_div_cancel₀ _ hb]

lemma eval_root_of_mem {f : Q K} (h : input f ∈ Set.range polynomial) :
    ∃ z, eval f 1 z = 0 := by
  obtain ⟨⟨z,t⟩,ht⟩ := h
  have h₁ := congrArg Prod.fst ht
  have h₂ : t = (f.b,f.c,f.d,f.e) := congrArg Prod.snd ht
  subst t
  refine ⟨z,?_⟩
  simp only [input,polynomial,eval] at h₁ ⊢
  linear_combination h₁

variable [CompleteSpace K] [CharZero K]
variable {X : Type} [TopologicalSpace X] {F : X → Q K} {z : X}

lemma root_open {x y : K} (hx : x ≠ 0) (hz : eval (F z) x y = 0)
    (hd : disc (F z) ≠ 0) (hc : ContinuousQuartic.ContinuousQ F) :
    ∀ᶠ z' in 𝓝 z, ∃ u, eval (F z') 1 u = 0 := by
  let H (w : X) := shear (F w) (y/x)
  have hH : Continuous (fun w => input (H w)) := by
    obtain ⟨_,_,_,_,_⟩ := hc
    unfold H input shear
    fun_prop
  have ha : (H z).a = 0 := by
    have he : eval (H z) 1 0 = 0 := by
      dsimp only [H]
      rw [shear_eval,zero_add,mul_one,show eval (F z) 1 (y/x) = x⁻¹^4 * eval (F z) x y by
        rw [← eval_scale,inv_mul_cancel₀ hx,div_eq_mul_inv,mul_comm y],hz,mul_zero]
    simpa [eval] using he
  have hb : (H z).b ≠ 0 := by
    intro he
    apply hd
    rw [←shear_disc (F z) (y/x)]
    change disc (H z) = 0
    simp [disc,ha,he]
  filter_upwards [hH.continuousAt.preimage_mem_nhds (open_family ha hb)] with z' hz'
  obtain ⟨u,hu⟩ := eval_root_of_mem (f:=H z') hz'
  dsimp only [H] at hu
  rw [shear_eval] at hu
  exact ⟨_,hu⟩

lemma root_eventually {B : Mat K} (hd : disc (firstQuartic B) ≠ 0) (h : HasRoot B) :
    ∀ᶠ B' in 𝓝 B, HasRoot B' := by
  obtain ⟨x,y,hx|hy,hxy⟩ := h
  · filter_upwards [root_open hx hxy hd ContinuousQuartic.continuous_firstQuartic] with B' hB'
    obtain ⟨z,hz⟩ := hB'
    exact ⟨1,z,Or.inl one_ne_zero,hz⟩
  · rw [←flip_disc] at hd
    rw [←flip_eval] at hxy
    have hc := ContinuousQuartic.continuous_firstQuartic (K:=K)
    have hf : ContinuousQuartic.ContinuousQ (fun C : Mat K => flip (firstQuartic C)) :=
      ⟨hc.e,hc.d,hc.c,hc.b,hc.a⟩
    filter_upwards [root_open (z:=B) (F:=fun C => flip (firstQuartic C)) (x:=y) (y:=x) hy hxy hd hf] with B' hB'
    obtain ⟨z,hz⟩ := hB'
    rw [flip_eval] at hz
    exact ⟨z,1,Or.inr one_ne_zero,hz⟩

end Cover

variable {K : Type} [NontriviallyNormedField K] [ProperSpace K]

lemma hasRoot_closed : IsClosed {B : Mat K | HasRoot B} := by
  let S := sphere (0 : K × K) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (z : Mat K × S) := eval (firstQuartic z.1) z.2.val.1 z.2.val.2
  have hf : Continuous f :=
    Cover.tensor_eval continuous_fst continuous_snd.subtype_val.fst continuous_snd.subtype_val.snd
  have heq : {B : Mat K | HasRoot B} = Prod.fst '' (f ⁻¹' {0}) := by
    ext B
    constructor
    · rintro ⟨x,y,hx,hxy⟩
      obtain ⟨c,hc⟩ := Cover.norm_unit hx
      have hs : (c*x,c*y) ∈ S := mem_sphere_zero_iff_norm.mpr hc
      refine ⟨(B,⟨_,hs⟩),?_,rfl⟩
      change eval (firstQuartic B) (c*x) (c*y) = 0
      rw [eval_scale,hxy,mul_zero]
    · rintro ⟨⟨B,⟨⟨x,y⟩,hS⟩⟩,h,rfl⟩
      refine ⟨x,y,?_,h⟩
      by_contra! he
      have hs := mem_sphere_zero_iff_norm.mp hS
      rw [he.1,he.2,show ((0:K),(0:K)) = (0:K × K) from rfl,norm_zero] at hs
      exact zero_ne_one hs
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hf)

theorem hasRoot_eventually [CharZero K] {B : Mat K} (h : disc (firstQuartic B) ≠ 0) :
    ∀ᶠ B' in 𝓝 B, HasRoot B' ↔ HasRoot B := by
  by_cases hs : HasRoot B
  · exact (Cover.root_eventually h hs).mono fun _ h' => iff_of_true h' hs
  · filter_upwards [hasRoot_closed.isOpen_compl.eventually_mem hs] with B' h'
    exact iff_of_false h' hs

end TwoMarked.LocalLift

#print axioms TwoMarked.LocalLift.hasRoot_eventually
