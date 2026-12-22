import SectionAtlasClass

/-!
# An atlas around a regular label

Start with one tensor in each orbit. Choose analytic branches through those
particular tensors. Their union continues to meet all soluble orbits, and
the number of orbits is locally constant.
-/

noncomputable section
open Filter Topology
open scoped Classical
namespace TwoMarked.SectionAtlas
open Jacobian Orbit LocalLift

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {a : Y K}

theorem params_continuous : Continuous (params (K:=K)) := by
  unfold params
  fun_prop

theorem good_near (hg : Good a) : ∀ᶠ b in 𝓝 a, Good b := by
  have hd : Continuous (fun b : Y K => (modelAt b).Δ) := by
    simp only [modelAt,weier,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    fun_prop
  have hr : Continuous (fun b : Y K => scale 4 b 2 + 2*scale 4 b 3) := by fun_prop
  exact (hd.continuousAt.eventually_ne hg.1).and (hr.continuousAt.eventually_ne hg.2)

variable [ProperSpace K] [IsAbsoluteValue (norm : K → ℝ)] [CharZero K]

theorem order_near (hg : Good a) :
    ∀ᶠ b in 𝓝 a, LocalMass.order (modelAt b) = LocalMass.order (modelAt a) :=
  params_continuous.continuousAt.tendsto.eventually
    (LocalMass.marked_eventually (x := params a) hg.1)

theorem soluble_near {σ : Y K → V K} (hg : Good a)
    (ha : AnalyticAt K σ a) (he : invariant (σ a) = scale 4 a)
    (hs : Soluble (pack.symm (σ a))) :
    ∀ᶠ b in 𝓝 a, Soluble (pack.symm (σ b)) := by
  have hl : invariant (pack (pack.symm (σ a))) = scale 4 a := by
    rw [LinearEquiv.apply_symm_apply,he]
  have ht := unpack_continuous.continuousAt.tendsto.comp ha.continuousAt.tendsto
  filter_upwards [ht.eventually (Cover.soluble_eventually (regular_quartic hg hl))] with b hb
  exact hb.mpr hs

def Smooth : Prop :=
  ∀ {b : Y K} {B : Mat K}, Good b → invariant (pack B) = scale 4 b → Regular B

theorem at_near {P : Patch K} {s : Set (Mat K)}
    (hsmooth : Smooth (K:=K)) (hg : Good a) (hs : IsCompact s)
    (hb : ∀ᶠ b in 𝓝 a, BoundedBy s b)
    (hf : ∀ᶠ b in 𝓝 a, Finite (Classes b) ∧ Nat.card (Classes b) = P.n)
    (ho : LocalMass.order (modelAt a) = P.e)
    (hsol : ∀ i, Soluble (P.rep i a)) (hr : P.Reaches a)
    (hσ : ∀ i, ∀ᶠ b in 𝓝 a, AnalyticAt K (P.σ i) b ∧ invariant (P.σ i b) = scale 4 b) :
    ∀ᶠ b in 𝓝 a, P.At b := by
  have ha (i) := (hσ i).self_of_nhds.1
  have he (i) := (hσ i).mono fun _ h => h.2
  have hl (i) : invariant (pack (P.rep i a)) = scale 4 a := by
    rw [Patch.rep,LinearEquiv.apply_symm_apply,(he i).self_of_nhds]
  have hR := reaches_near hs hb ha (fun i => hsmooth hg (hl i)) he hr
  have hS : ∀ᶠ b in 𝓝 a, ∀ i, Soluble (P.rep i b) :=
    eventually_all.mpr fun i => soluble_near hg (ha i) (he i).self_of_nhds (hsol i)

  have hx := eventually_all.mpr hσ
  filter_upwards [good_near hg,hx,hx.eventually_nhds,hS,hR,hf,order_near hg]
    with b hgb hxb hloc hsolb hrb hf' horder
  have hl' (i) : invariant (pack (P.rep i b)) = scale 4 b := by
    rw [Patch.rep,LinearEquiv.apply_symm_apply,(hxb i).2]
  exact ⟨hgb,fun i => (hxb i).1,fun i => hsmooth hgb (hl' i),
    fun i => hloc.mono (fun _ h => (h i).2),hsolb,
    cover_of_reaches hrb hf'.1 hf'.2 (fun i => (hxb i).2) hsolb,
    fun i => (stab_card hgb (hl' i)).trans (horder.trans ho)⟩

theorem patch_near {s : Set (Mat K)} (hsm : Smooth (K:=K)) (hg : Good a)
    (hs : IsCompact s) (hb : ∀ᶠ b in 𝓝 a, BoundedBy s b)
    (hf : ∀ᶠ b in 𝓝 a, Finite (Classes b) ∧ Nat.card (Classes b) = Nat.card (Classes a)) :
    ∃ P : Patch K, P.n = Nat.card (Classes a) ∧ P.e = LocalMass.order (modelAt a) ∧
      (∀ i, P.rep i a ∈ s) ∧ ∀ᶠ b in 𝓝 a, P.At b := by
  obtain ⟨R,hR,hcov⟩ := representatives hb.self_of_nhds hf.self_of_nhds.1
  choose σ hσ hσ' using fun i => branch (hsm hg (hR i).2.1) (hR i).2.1
  let P := Patch.mk _ (LocalMass.order (modelAt a)) σ
  have he (i) : P.rep i a = R i := by
    change pack.symm (σ i a) = R i
    rw [hσ,LinearEquiv.symm_apply_apply]
  refine ⟨P,rfl,rfl,fun i => by rw [he]; exact (hR i).1,?_⟩
  apply at_near hsm hg hs hb hf rfl _ _ hσ'
  · intro i
    rw [he]
    exact (hR i).2.2
  · intro B hl hs'
    obtain ⟨i,g,hg⟩ := hcov B hl hs'
    exact ⟨i,g,by rw [he,hg]⟩

end TwoMarked.SectionAtlas
#print axioms TwoMarked.SectionAtlas.patch_near
