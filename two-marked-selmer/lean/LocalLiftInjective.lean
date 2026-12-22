import LocalLiftOrbit

/-! # Rational orbit equality detects doubles

The difference of two transporters with a common image stabilizes the
zero section and is therefore a unique two-torsion point. Adjusting the
difference of two geometric halves by this point makes it rational. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit Obstruction
variable {F : Type} [Field F] [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "ι" => (algebraMap F K)
variable {a b r s : F} {a' b' r' s' : AlgebraicClosure F}

lemma common_transport (e : Extension a b r s a' b' r' s')
    (hd : (weier a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0)
    {P Q : (weier a b r s).toAffine.Point} {U V : (weier a' b' r' s').toAffine.Point}
    (hu : U + U = e.send P) (hv : V + V = e.send Q)
    {g f : Orbit.G K} (he : g • B0 a' b' r' s' = f • B0 a' b' r' s')
    (hg : ∀ σ, g⁻¹ * γ F σ g = inclusion (e.act σ U - U) (e.twice hu σ))
    (hf : ∀ σ, f⁻¹ * γ F σ f = inclusion (e.act σ V - V) (e.twice hv σ)) :
    IsDouble (P-Q) := by
  have hfix : (g⁻¹ * f) • B0 a' b' r' s' = B0 a' b' r' s' := by
    rw [mul_smul,← he,inv_smul_smul]
  obtain ⟨T,hT,ht⟩ := (inclusion_stabilizer (e.delta hd) (e.separate hm) _).mp hfix
  have hpoint (σ) : e.act σ (U+T-V) = U+T-V := by
    have ht' : e.act σ T + e.act σ T = 0 := by rw [← map_add,hT,map_zero]
    have h₁ : (e.act σ U-U)+e.act σ T+((e.act σ U-U)+e.act σ T) = 0 := by
      rw [add_add_add_comm,e.twice hu,ht',add_zero]
    have h₂ : T+(e.act σ V-V)+(T+(e.act σ V-V)) = 0 := by
      rw [add_add_add_comm,hT,e.twice hv,add_zero]
    have hc : (e.act σ U-U)+e.act σ T = T+(e.act σ V-V) := by
      apply inclusion_injective _ _ h₁ h₂
      rw [inclusion_add (e.delta hd) (e.separate hm) _ _ (e.twice hu σ) ht',
        inclusion_add (e.delta hd) (e.separate hm) _ _ hT (e.twice hv σ),
        ← hg,← hf,← e.act_inclusion hd hm σ T hT ht',ht,map_mul,map_inv]
      group
    rw [map_sub,map_add]
    calc
      _ = ((e.act σ U-U)+e.act σ T) + U - e.act σ V := by abel
      _ = _ := by rw [hc]; abel
  obtain ⟨R,hR⟩ := descends_point e hpoint
  refine ⟨R,e.send_injective ?_⟩
  rw [map_add,map_sub,hR,sub_add_sub_comm,add_add_add_comm,hu,hv,hT,add_zero]

theorem same_class_iff (hd : (E a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0)
    {P Q : (E a b r s).toAffine.Point} {B C : Mat F} (hB : Represents P B) (hC : Represents Q C) :
    (∃ g : Orbit.G F, g • B = C) ↔ IsDouble (P-Q) := by
  let e := Extension.canonical a b r s
  obtain ⟨U,hu⟩ := Extension.exists_half (e.delta hd) (e.send P)
  obtain ⟨g,hg,hg'⟩ := e.rep hd hm hB hu
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨V,hv⟩ := Extension.exists_half (e.delta hd) (e.send Q)
    obtain ⟨f,hf,hf'⟩ := e.rep hd hm hC hv
    refine common_transport e hd hm hu hv (g:=Orbit.G.map ι m * g) ?_ ?_ hf'
    · rw [mul_smul,hg,hf,Orbit.G.map_smul]
    · intro σ
      rw [map_mul,(γ_fixed_iff F _).mpr ⟨m,rfl⟩ σ, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left,hg']
  · rintro ⟨R,hR⟩
    have hv : U - e.send R + (U - e.send R) = e.send Q := by
      erw [sub_add_sub_comm,hu,← map_add,hR,map_sub,sub_sub_cancel]
    obtain ⟨f,hf,hf'⟩ := e.rep hd hm hC hv
    apply same_cocycle hg hf
    intro σ
    rw [hg',hf']
    apply inclusion_congr
    erw [map_sub,e.act_send,sub_sub_sub_cancel_right]

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.same_class_iff
