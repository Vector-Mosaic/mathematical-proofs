import SBounds
import SAnti
import QRFirst

/-!
# Finiteness in the opposite eigenspace

For an anti-invariant centre of infinite order, simultaneous detection
of its division and a full-order Selmer probe needs only one auxiliary
prime. The transferred derivative gives a cubic versus quadratic bound.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

set_option maxHeartbeats 2600000 in
theorem finite_anti (E : ShortCurve) {D : ℤ} (κ : QuadraticAction D)
    (hD : D < 0) (hcc : κ.χ cc = -1)
    (Y : Tate.Points E.model) (hY : addOrderOf Y = 0)
    (ha : ∀ g : GQ, Tate.act E.model g Y = (κ.χ g : ℤ) • Y)
    (hl : RamifiedLayers E Y κ.χ) : Finite E.model.sha := by
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hl
  let : H.FiniteIndex := finite_index H ho
  let : Fintype (GQ ⧸ H) := Fintype.ofFinite _
  have hind : 0 < H.index := Subgroup.index_pos
  obtain ⟨b,hb,hb'⟩ := uniform_multiplier E.model
  obtain ⟨L,hL,hrot⟩ := rotates E
  obtain ⟨E',K,hK,hprobe⟩ := anti_measure E κ hD Y hY ha
  apply finite_of_control E E'
  intro c d hc hd
  let C := d * K * H.index * L
  let A := c * H.index * L
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨8 * (b*H.index) * (A * (2*C) * 1)^2 * (H.index * C), ?_⟩
  intro ℓ j hp he he' z hz hf
  have hm := hz.pos
  have hr : Rotates E (ℓ^j) L := hrot ℓ j hp.out
  obtain ⟨U,hU⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective (n := ℓ^j)
    (by exact_mod_cast hm.ne') Y
  obtain ⟨g,qg,hg,hdg⟩ := hprobe hp.out he' U hU
  have f := opposite_test hU ha
  have hdg' : ℓ^j ∣ d * K * addOrderOf (opposite E κ.χ U g) := by
    rwa [opposite,hg,Units.val_one,one_smul]
  have h₁ := hf.initial (H := H) hz he hr
  have h₂ := detect hr hχ f qg hg hdg'
  obtain ⟨M,hM⟩ := hz.unram
  obtain ⟨q,hq,hq',hqm,hi,hy,hrq,huq⟩ :=
    both_probes ho hχ hcc hz f hU (fun x _ qx => opposite_comparison ha f x qx)
      h₁ h₂ (max N M)
  let : Fact q.Prime := ⟨hq'⟩
  obtain ⟨s,hs,δ,hδ,hw,α,hα,-⟩ := hN q ((le_max_left _ _).trans_lt hq) hi.1
  obtain ⟨k,t,hn,ht⟩ := hi.congruences s hqm
  have hred : ∀ g : GQ, ∀ i, s.red (Tate.act E.model g (α i)) =
      (κ.χ g : ℤ) • s.F (s.red Y) := by
    intro g i
    rw [hα.2.2, ha, map_zsmul, map_zsmul]
  obtain ⟨w,β,hw',hwc,hβ,hker,hval⟩ :=
    derived_cocycle H ho (plainAction E) κ.χ hχ δ hw.1 hw.2.1 α Y hα.1 ha hn ht hα.2.1
      s.red (s.F (s.red Y)) hred (fibre_trace_eq s Y hy)
  obtain ⟨i,hι,hi'⟩ := generator hδ
  have heq := hval i
  rw [hi',one_smul] at heq
  have hwi : 0 < addOrderOf (s.red (w i)) ∧
      ℓ^j ∣ (H.index * C) * addOrderOf (s.red (w i)) := by
    rw [heq,Nat.mul_comm H.index C,Nat.mul_assoc]
    exact fibre_order_bound s hqm hn ht hU hy huq
  have hbnd := sel_bound E (ℓ^j) q q hqm hz (fun h => (h rfl).elim)
    s hs H ho b hb' hb hi i hι (hM q (by omega) i hι) w hw' hwc β hβ
    (fun r _ he _ u hu => hker u (hw.2.2.1 r he u hu))
  refine precision_bound C A H.index (b*H.index) _ _ _ 1 1 hm hC hA hind
    (by positivity) (order_pos hm (hz.tor _)) hwi.1 Nat.one_pos (by omega)
    Nat.one_pos ?_ hwi.2 hbnd
  simpa only [mul_one] using hrq

#print axioms finite_anti
end PrimeTwists.ShaProof
