import ObstructionBase
import OrbitAddition
import OrbitChange
import GlueFixed

/-!
# Local representatives and their Kummer cocycles

For any geometric half of a rational point, a representative constructed from
any rational translate modulo doubles has a transporter with exactly the
specified cocycle. This includes representatives of the zero coset.
-/

noncomputable section
open scoped Classical
open WeierstrassCurve.Affine
open TwoMarked.Orbit (weier B0 transform factor CQ Mat G γ inclusion)
namespace TwoMarked.Obstruction

theorem inclusion_congr {L : Type} [Field L] {a b r s : L}
    {P Q : (weier a b r s).toAffine.Point}
    {hp : P+P=0} {hq : Q+Q=0} (h : P=Q) : inclusion P hp = inclusion Q hq := by
  subst Q
  rfl

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F
local notation "ι" => (algebraMap F K)

namespace Extension
variable {a b r s : F} {a' b' r' s' : AlgebraicClosure F} (e : Extension a b r s a' b' r' s')
variable {P : (weier a b r s).toAffine.Point} {U : (weier a' b' r' s').toAffine.Point}

theorem fixed_tuple (σ : K ≃ₐ[F] K) (g : Fin 4 → Orbit.Small F) :
    Transport.mapTuple σ.toAlgHom.toRingHom (Transport.mapTuple ι g) = Transport.mapTuple ι g := by
  funext i
  exact Matrix.ext fun j k => σ.commutes (g i j k)

variable [CharZero F]

theorem act_inclusion (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (σ : K ≃ₐ[F] K) (T : (weier a' b' r' s').toAffine.Point)
    (ht : T+T=0) (hu : e.act σ T + e.act σ T = 0) :
    γ F σ (inclusion T ht) = inclusion (e.act σ T) hu := by
  rw [Orbit.γ_apply]
  apply Orbit.inclusion_map σ.toAlgHom.toRingHom (e.delta hd) (e.separate hr) _ (e.act σ) (e.act_some σ)
  obtain ⟨ha,hb,hr',hs⟩ := e.fixed σ
  rw [Orbit.map_B0]
  change B0 (σ a') (σ b') (σ r') (σ s') = _
  rw [ha,hb,hr',hs]

theorem double_rep (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (hp : LocalLift.IsDouble P) (hu : U + U = e.send P) :
    ∃ g : G K, g • B0 a' b' r' s' = (ι).mapMatrix (B0 a b r s) ∧
      ∀ σ : K ≃ₐ[F] K, g⁻¹ * γ F σ g = inclusion (e.act σ U - U) (e.twice hu σ) := by
  obtain ⟨Q,rfl⟩ := hp
  let W := U - e.send Q
  have hw : W + W = 0 := by
    dsimp only [W]
    rw [sub_add_sub_comm,← map_add,hu,sub_self]
  refine ⟨inclusion W hw,(Orbit.inclusion_realizes W hw).fixes.trans e.map_B0.symm,fun σ => ?_⟩
  have hf : e.act σ W + e.act σ W = 0 := by rw [← map_add,hw,map_zero]
  have he : W + (e.act σ U - U) = e.act σ W := by
    dsimp only [W]
    rw [map_sub,e.act_send]
    abel
  have hh := show W + (e.act σ U - U) + (W + (e.act σ U - U)) = 0 by rw [he,hf]
  apply (inv_mul_eq_iff_eq_mul).mpr
  rw [e.act_inclusion hd hr σ _ hw hf,← Orbit.inclusion_add (e.delta hd) (e.separate hr) _ _ _ _ hh]
  exact inclusion_congr he.symm

theorem generic_rep (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (hn : ¬ LocalLift.IsDouble P) (hu : U+U=e.send P)
    {x y : F} {h : (weier a b r s).toAffine.Nonsingular x y}
    {Q : (weier a b r s).toAffine.Point} (he : P+(Q+Q) = Point.some x y h)
    {d : Fin 4 → Orbit.Small F} (hd' : factor d * (-y) = 1) :
    ∃ g : G K, g • B0 a' b' r' s' = (ι).mapMatrix (transform d (CQ a r s x y)) ∧
      ∀ σ : K ≃ₐ[F] K, g⁻¹ * γ F σ g = inclusion (e.act σ U - U) (e.twice hu σ) := by
  have hn' : ¬ LocalLift.IsDouble (Point.some x y h) := by
    rintro ⟨V,hv⟩
    apply hn
    exact ⟨V-Q,by rw [sub_add_sub_comm,hv,← he,add_sub_cancel_right]⟩
  have hc : U + e.send Q + (U + e.send Q) = e.send (Point.some x y h) := by
    rw [add_add_add_comm,hu,← map_add,← map_add,he]
  obtain ⟨u,A,H,hu',ha,hb⟩ := e.good_half hn' hc
  obtain ⟨h',hs⟩ := e.send_some x y h
  rw [hu',hs] at hc
  have hf : factor (Transport.mapTuple ι d) * (-ι y) = 1 := by
    rw [Transport.map_factor,← map_neg,← map_mul,hd',map_one]
  obtain ⟨g,hg,hσ⟩ := Transport.point_section (e.delta hd) (e.separate hr) hc ha hb hf
  refine ⟨g,?_,fun σ => ?_⟩
  · rw [Transport.map_transform,Transport.map_CQ,e.fa,e.fr,e.fs,hg]
  obtain ⟨fa,fb,fr,fs⟩ := e.fixed σ
  obtain ⟨hσ',hσ''⟩ := e.act_some σ u A H
  refine hσ σ.toAlgHom.toRingHom fa fb fr fs (σ.commutes _) (σ.commutes _) (fixed_tuple σ d)
    _ _ hσ' ?_
  change Point.some u A H + _ = Point.some (σ u) (σ A) hσ'
  rw [← hσ'',← hu',map_add,e.act_send]
  abel

theorem rep (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    {B : Mat F} (h : LocalLift.Represents P B) (hu : U+U=e.send P) :
    ∃ g : G K, g • B0 a' b' r' s' = (ι).mapMatrix B ∧
      ∀ σ : K ≃ₐ[F] K, g⁻¹ * γ F σ g = inclusion (e.act σ U - U) (e.twice hu σ) := by
  rcases h with ⟨hp,rfl⟩ | ⟨hn,_,_,_,_,he,_,_,_,hd',rfl⟩
  · exact e.double_rep hd hr hp hu
  · exact e.generic_rep hd hr hn hu he hd'

end Extension

theorem same_cocycle [CharZero F] {B C : Mat F} {D : Mat K} {g h : G K}
    (hg : g • D = (ι).mapMatrix B) (hh : h • D = (ι).mapMatrix C)
    (he : ∀ σ, g⁻¹ * γ F σ g = h⁻¹ * γ F σ h) :
    ∃ m : G F, m • B = C := by
  have hf (σ : K ≃ₐ[F] K) : γ F σ (h*g⁻¹) = h*g⁻¹ := by
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul.mp (he σ).symm]
    group
  obtain ⟨m,hm⟩ := (Orbit.γ_fixed_iff F _).mp hf
  have hb : (ι).mapMatrix (m • B) = (ι).mapMatrix C := by
    rw [Orbit.G.map_smul,hm,← hg,← hh,mul_smul,inv_smul_smul]
  exact ⟨m,Matrix.ext fun i j => (ι).injective (congrArg (fun H : Mat K => H i j) hb)⟩

theorem same_representative [CharZero F] {a b r s : F}
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    {P : (weier a b r s).toAffine.Point} {B C : Mat F}
    (hb : LocalLift.Represents P B) (hc : LocalLift.Represents P C) :
    ∃ g : G F, g • B = C := by
  let e := Extension.canonical a b r s
  obtain ⟨U,hU⟩ := Extension.exists_half (e.delta hd) (e.send P)
  obtain ⟨g,hg,hg'⟩ := e.rep hd hr hb hU
  obtain ⟨h,hh,hh'⟩ := e.rep hd hr hc hU
  exact same_cocycle hg hh (fun σ => (hg' σ).trans (hh' σ).symm)

end TwoMarked.Obstruction

#print axioms TwoMarked.Obstruction.Extension.rep
#print axioms TwoMarked.Obstruction.same_representative
