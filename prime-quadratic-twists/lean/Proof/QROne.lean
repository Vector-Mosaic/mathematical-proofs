import QRHit
import QRDoubleDerive
import QRBounds
import QRRank
import QRPrecision
import KDNoBoth

/-!
# Two layers imply rank one

If a second rational direction existed, at each precision one could
annihilate its local class at the first prime by a combination with
bounded leading coefficient. An integral linear functional that kills
the original point still detects this combination. Choose the second
prime to detect it together with a division of the first derivative.
Global reciprocity now gives a bound independent of the precision.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve

variable {E : ShortCurve} {χ : GQ →* ℤˣ} {p j : ℕ}

theorem InertTest.square (h : InertTest E χ j p) :
    Quiet E (2^j) (frob p * frob p) := by
  obtain ⟨u,hu⟩ := h.2.1
  exact square_fixed E j _ u hu

theorem InertTest.congruences [Fact p.Prime] (h : InertTest E χ j p) (s : Fibre E p) :
    ∃ (k : ℕ) (b : ℤ), p + 1 = 2^j * k ∧ fibreTrace s = ((2^j : ℕ) : ℤ) * b := by
  obtain ⟨u,hu⟩ := h.2.1
  have hn := frob_congruence E p Fact.out s.odd u j hu
  obtain ⟨b,hb⟩ := fibre_trace_dvd s j (by rw [sq]; exact h.square) hn
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,b,hk,hb⟩

set_option maxHeartbeats 3000000 in
theorem two_layers_rank_one (E : ShortCurve) (χ : GQ →* ℤˣ) (hcc : χ cc = -1)
    (Y : E.model.toAffine.Point) (hY : addOrderOf Y = 0)
    (hl : TwoLayers E (Tate.rational E.model Y) χ) : E.rank = 1 := by
  refine rank_one_of_coordinates E Y hY ?_
  intro θ hθ W
  by_contra hW
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := hl
  let : H.FiniteIndex := finite_index H ho
  let : Fintype (GQ ⧸ H) := Fintype.ofFinite _
  have hind : 0 < H.index := Subgroup.index_pos
  obtain ⟨M,hM⟩ := eventually_inr_mem H ho
  obtain ⟨b,hb,hb'⟩ := uniform_multiplier E.model
  obtain ⟨D,hD,probe⟩ := rational_probes E H
  obtain ⟨f₀,h₀⟩ := Tate.integral_coordinate Y hY
  let f := f₀.toAddMonoidHom
  let C := D * (f Y).natAbs
  let K := H.index * 32
  let z₀ := (θ W).natAbs
  have hC : 0 < C := Nat.mul_pos hD (Int.natAbs_pos.mpr h₀)
  have hz₀ : 0 < z₀ := Int.natAbs_pos.mpr hW
  let j := 8 * (b * H.index) * (D * (2 * C) * z₀)^2 * (K * C)
  have hm : 0 < 2^j := by positivity
  obtain ⟨V,hV⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective
    (n := 2 ^ j) (by norm_num) (Tate.rational E.model Y)
  obtain ⟨g,hg,qg,hprobe⟩ := probe j Y V hV f
  obtain ⟨p,hp,hp',hp₂,ihp,hpY⟩ :=
    rational_prime E H ho hχ hcc j Y V hV hg qg hprobe (max N M)
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨s,hs,δ,hδ,α,hα,L,hL⟩ := hN p ((le_max_left _ _).trans_lt hp) ihp.1
  obtain ⟨a,hk,hk',r,hkill⟩ := first_relation E j W Y V hV p hp₂ ihp.square
    ihp.2.2 C hC.ne' hpY
  let R := a • W + r • Y
  have hlin : D * (θ R).natAbs = D * a * z₀ := by
    simp [R,map_add,map_zsmul,hθ,z₀,mul_assoc,Int.natAbs_mul]
  obtain ⟨T,hT⟩ := (E.model⁄Tate.K).toAffine.nsmul_surjective
    (n := 2 ^ j) (by norm_num) (Tate.rational E.model R)
  obtain ⟨x,hx,qx,hR⟩ := probe j R T hT θ
  rw [hlin] at hR
  obtain ⟨k,c,hn,ha⟩ := ihp.congruences s
  have hfix := fun g => Tate.act_rational E.model g Y
  obtain ⟨z,U,_,hzc,hzt,hu,hU,hA,hred⟩ :=
    first_derivative H ho χ hχ s hs δ hδ _ hfix α hα hm hn ha
  obtain ⟨ι,hι,d,hd,hd'⟩ := inertia_witness p hp₂
  let i : H := ⟨ι,hM p ((le_max_right _ _).trans_lt hp) ι hι⟩
  have hlarge : 2^j ∣ (C * H.index) * addOrderOf (z i) := by
    rw [mul_assoc,← fibre_red_order s _ (hzt i),hred i hι]
    exact (fibre_order_bound s hn ha hV (hfix _) hpY (hδ.2.2.2 i d hd hd')).2
  obtain ⟨q,hq,hq',_,ihq,hqA,hqR,hqU⟩ :=
    combined_prime H ho hχ hcc hδ j R T hT _ U hu
      (z := z) ⟨hzc,hzt⟩ hU hA hx qx hR i (inert_red_torsion s (hs ι hι) j)
      (inert_red_division s (hs ι hι) j R T hT) hlarge (max (max L M) p)
  let : Fact q.Prime := ⟨hq'⟩
  obtain ⟨t,ht,ε,hε,hgrid⟩ := hL q (by omega) ihq.1
  obtain ⟨l,c',hn',ha'⟩ := ihq.congruences t
  obtain ⟨i',hi',⟨u,hu',hu''⟩,hbnd⟩ := second_bound E j p q R T hT hkill t ht H ho
    (hM q (by omega)) b hb' hb ihq.square ihq.2.2
  obtain ⟨w,A,hw,hwc,hβ,hker,hform⟩ :=
    double_derived_cocycle s t H ho χ δ ε hδ hε _ hfix α hα hgrid hn ha hn' ha'
  have hbnd' := hbnd w hw hwc A hβ (fun e _ ep eq h hh =>
    hker h (hδ.2.2.1 e ep h hh) (hε.2.2.1 e eq h hh))
  have ht' : 0 < addOrderOf (t.red (w i')) ∧ 2^j ∣ K * C * addOrderOf (t.red (w i')) := by
    rw [hform i' (hδ.2.2.1 q (by omega) i' hi')]
    rw [show K * C = C * H.index * 32 * 1 by unfold K; ring,mul_assoc (C * H.index * 32)]
    simpa only [one_smul] using
      (fibre_order_bound (L := 1) t hn' ha' hu hqA hqU (hε.2.2.2 i' u hu' hu''))
  have hr : 0 < addOrderOf (Tate.act E.model (frob q * frob q) T - T) :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (kummer_torsion E.model _ R T hT _)) hm
  have he := precision_bound C D K (b*H.index) _ _ _ a z₀ hm hC hD
    (by unfold K; positivity) (by positivity) hr ht'.1 hk hk' hz₀ hqR ht'.2 hbnd'
  exact (Nat.lt_two_pow_self (n := j)).not_ge he

#print axioms two_layers_rank_one
end PrimeTwists.Descent
