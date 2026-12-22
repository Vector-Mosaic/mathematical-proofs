import LocalMassCubic
import LocalLiftRoot
import OrbitGeometric

/-! The size of the local two-torsion subgroup is locally constant on
the smooth label locus at every real and finite place. The root test
uses compact projective directions for closedness and the simple-root
implicit function theorem for openness. No reduction modulo p is needed. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalMass
open Filter Topology Metric LocalLift

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [ProperSpace K]

def hom (C : Coeff K) (x y : K) := 4*x^3 + C.1*x^2*y + C.2.1*x*y^2 + C.2.2*y^3

lemma root_closed : IsClosed {C : Coeff K | ∃ x, poly C x = 0} := by
  let S := sphere (0 : K × K) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (z : Coeff K × S) := hom z.1 z.2.val.1 z.2.val.2
  have hf : Continuous f := by unfold f hom; fun_prop
  have heq : {C : Coeff K | ∃ x, poly C x = 0} = Prod.fst '' (f ⁻¹' {0}) := by
    ext C
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨c,hc⟩ := Cover.norm_unit (Or.inr one_ne_zero : x ≠ 0 ∨ (1:K) ≠ 0)
      have hs : (c*x,c*1) ∈ S := mem_sphere_zero_iff_norm.mpr hc
      refine ⟨(C,⟨_,hs⟩),?_,rfl⟩
      change hom C (c*x) (c*1) = 0
      unfold hom
      unfold poly at hx
      linear_combination c^3 * hx
    · rintro ⟨⟨C,⟨⟨x,y⟩,hS⟩⟩,h,rfl⟩
      change hom C x y = 0 at h
      have hy : y ≠ 0 := by
        intro e
        have hx : x = 0 := by simpa [hom,e] using h
        have hs := mem_sphere_zero_iff_norm.mp hS
        rw [hx,e,show ((0:K),(0:K)) = (0:K × K) from rfl,norm_zero] at hs
        exact zero_ne_one hs
      refine ⟨x/y,?_⟩
      unfold poly
      field_simp
      unfold hom at h
      linear_combination h
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hf)

lemma root_eventually {C : Coeff K} (hd : disc C ≠ 0) :
    ∀ᶠ B in 𝓝 C, (∃ t, poly B t = 0) ↔ (∃ t, poly C t = 0) := by
  by_cases h : ∃ t, poly C t = 0
  case neg =>
    filter_upwards [root_closed.isOpen_compl.eventually_mem h] with B hB
    exact iff_of_false hB h
  obtain ⟨t,ht⟩ := h
  let F (B : Coeff K) : QuarticGap.Q K := ⟨poly B t,slope B t,quad B t,4,0⟩
  have hc : Continuous (fun B => Cover.input (F B)) := by
    unfold Cover.input F poly slope quad
    fun_prop
  have hb : (F C).b ≠ 0 := by
    change slope C t ≠ 0
    intro h
    exact hd (by rw [disc_translate ht,h];ring)
  have ha : (F C).a = 0 := ht
  filter_upwards [hc.continuousAt.preimage_mem_nhds (Cover.open_family ha hb)] with B hB
  obtain ⟨z,hz⟩ := Cover.eval_root_of_mem (f := F B) hB
  refine iff_of_true ⟨t+z,?_⟩ ⟨t,ht⟩
  dsimp only [F,QuarticGap.eval,slope,quad,poly] at hz ⊢
  linear_combination hz

variable [IsAbsoluteValue (norm : K → ℝ)] [DecidableEq K]

theorem order_eventually {X : Type} [TopologicalSpace X] {W : X → WeierstrassCurve K} {x : X}
    (hc : ContinuousAt (fun y => coeff (W y)) x) (hd : (W x).Δ ≠ 0) :
    ∀ᶠ y in 𝓝 x, order (W y) = order (W x) := by
  have hdisc (y : X) : disc (coeff (W y)) = 16 * (W y).Δ := (W y).twoTorsionPolynomial_discr
  have hD : disc (coeff (W x)) ≠ 0 := by rw [hdisc]; exact mul_ne_zero (by norm_num) hd
  have hsq : ∀ᶠ v in 𝓝 (disc (coeff (W x))), IsSquare v ↔ IsSquare (disc (coeff (W x))) := by
    by_cases h : IsSquare (disc (coeff (W x)))
    · exact (Cover.open_squares hD h).mono (fun _ hu => iff_of_true hu h)
    · filter_upwards [Cover.square_closed.isOpen_compl.eventually_mem h] with v hv
      exact iff_of_false hv h
  have hcont : Continuous (disc (K:=K)) := by unfold disc Cubic.discr; fun_prop
  have hdc := hcont.continuousAt.comp hc
  filter_upwards [hc.tendsto.eventually (root_eventually hD),hdc.tendsto.eventually hsq,
      hdc.tendsto.eventually_ne hD] with y hy hs hyD
  have hdy : (W y).Δ ≠ 0 := fun e => hyD (by simp only [Function.comp_apply,hdisc,e,mul_zero])
  rw [order_classify _ hdy,order_classify _ hd]
  exact congrArg (· + 1) (if_congr hy (if_congr hs rfl rfl) rfl)

/-- Local stabilizer order on the actual four-coordinate labels. -/
theorem marked_eventually {x : Orbit.Data K}
    (hd : (Orbit.weier x.1 x.2.1 x.2.2.1 x.2.2.2).Δ ≠ 0) :
    ∀ᶠ y in 𝓝 x, order (Orbit.weier y.1 y.2.1 y.2.2.1 y.2.2.2) =
      order (Orbit.weier x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  refine order_eventually (W := fun y : Orbit.Data K => Orbit.weier y.1 y.2.1 y.2.2.1 y.2.2.2)
    ?_ hd
  simp only [coeff,Orbit.weier,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  fun_prop

end TwoMarked.LocalMass
#print axioms TwoMarked.LocalMass.marked_eventually
