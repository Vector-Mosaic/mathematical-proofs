import SBounds
import SRelation
import QRDoubleDerive

/-!
# Finiteness in the rational eigenspace

At the first prime, subtract a multiple of the rational Kummer class
from a bounded multiple of the Selmer class. The resulting class vanishes
locally but its image in the Tate–Shafarevich group still has large order.
At the second prime, compare this order with the ramification of the
transferred double derivative.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Descent
open scoped Classical WeierstrassCurve

set_option maxHeartbeats 3400000 in
theorem finite_rational (E : ShortCurve) (χ : GQ →* ℤˣ) (hcc : χ cc = -1)
    (Y : E.model.toAffine.Point) (hY : addOrderOf Y = 0)
    (hl : RamifiedLayers E (Tate.rational E.model Y) χ) : Finite E.model.sha := by
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hl
  let : H.FiniteIndex := finite_index H ho
  let : Fintype (GQ ⧸ H) := Fintype.ofFinite _
  have hind : 0 < H.index := Subgroup.index_pos
  obtain ⟨b,hb,hb'⟩ := uniform_multiplier E.model
  obtain ⟨L,hL,hrot⟩ := rotates E
  obtain ⟨θ,hθ⟩ := Tate.integral_coordinate Y hY
  let f := θ.toAddMonoidHom
  have hf : 0 < (f Y).natAbs := Int.natAbs_pos.mpr hθ
  apply finite_of_control E E
  intro c _ hc _
  let C := c * (f Y).natAbs * H.index * L
  let D := c * H.index * L
  let K := H.index * H.index * L
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨8 * (b*H.index) * (D * (2*C) * 1)^2 * (K * C), ?_⟩
  intro ℓ j hp he _ z hz hfz
  have hm := hz.pos
  have hr : Rotates E (ℓ^j) L := hrot ℓ j hp.out
  obtain ⟨V,hV⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective (n := ℓ^j)
    (by exact_mod_cast hm.ne') (Tate.rational E.model Y)
  obtain ⟨p,hpN,hp',hpm,ihp,hpY⟩ := first_probe ho hχ hcc Y hV he hr f N
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨s,hs,δ,hfull,hδ,α,hα,Q,hQ⟩ := hN p hpN ihp.1
  obtain ⟨a,ha,ha',r,hw,hkill⟩ := first_relation E (ℓ^j) hz Y V hV p hpm ihp C hC.ne' hpY
  have h₁ := hfz.adjusted (H := H) a r V hw he hr
  obtain ⟨k,v,hn,hv⟩ := ihp.congruences s hpm
  have hfix := fun g => Tate.act_rational E.model g Y
  obtain ⟨t,U,_,htc,htt,hu,hU,hA,hred⟩ :=
    first_derivative H ho χ hχ s hs δ hδ _ hfix α hα hm hn hv
  have ht : TestMap E (ℓ^j) χ t := ⟨htc,htt⟩
  obtain ⟨i,hi,hi'⟩ := generator hfull
  have hlarge : ℓ^j ∣ (C * H.index) * addOrderOf (t i) := by
    rw [mul_assoc,← red_order s hpm _ (htt i),hred i hi,hi',one_smul]
    exact (fibre_order_bound s hpm hn hv hV (hfix _) hpY).2
  have h₂ := detect hr hχ ht (inertia_quiet s hpm (hs i hi)) (hχ i) hlarge
  obtain ⟨M,hM⟩ := hw.unram
  obtain ⟨q,hq,hq',hqm,ihq,hqA,hqw,hqU⟩ :=
    both_probes ho hχ hcc hw ht hu (fun x hx qx =>
      derivative_comparison hχ hδ ht hU hA x hx qx hcc) h₁ h₂ (max (max Q M) p)
  let : Fact q.Prime := ⟨hq'⟩
  obtain ⟨s',hs',ε,hfull',hε,hgrid⟩ := hQ q (by omega) ihq.1
  obtain ⟨l,v',hn',hv'⟩ := ihq.congruences s' hqm
  obtain ⟨i',hi₀,hi₁⟩ := generator hfull'
  obtain ⟨w,A,hwl,hwc,hβ,hker,hval⟩ :=
    double_derived_cocycle s s' H ho χ δ ε hδ hε _ hfix α hα hgrid hn hv hn' hv'
  have hbnd := sel_bound E (ℓ^j) p q hqm hw (fun _ => hkill) s' hs' H ho b hb' hb ihq
    i' hi₀ (hM q (by omega) i' hi₀) w hwl hwc A hβ
    (fun e _ ep eq h hh => hker h (hδ.2.2.1 e ep h hh) (hε.2.2.1 e eq h hh))
  have hbnd' : 0 < addOrderOf (s'.red (w i')) ∧
      ℓ^j ∣ K * C * addOrderOf (s'.red (w i')) := by
    rw [hval i' (hδ.2.2.1 q (by omega) i' hi₀), hi₁, one_smul]
    rw [show K * C = C * H.index * H.index * L by unfold K; ring]
    simpa only [one_smul, one_mul] using
      (fibre_order_bound (L := 1) s' hqm hn' hv' hu hqA hqU)
  refine precision_bound C D K (b*H.index) _ _ _ a 1 hm hC hD hK (by positivity)
    (order_pos hm (hw.tor _)) hbnd'.1 ha ha' Nat.one_pos ?_ hbnd'.2 hbnd
  simpa only [mul_one] using hqw

#print axioms finite_rational
end PrimeTwists.ShaProof
