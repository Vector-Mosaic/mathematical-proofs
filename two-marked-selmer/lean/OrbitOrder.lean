import LocalLiftOrbit
import LocalMassCubic

/-! A transporter identifies the stabilizer of any rational tensor
with the two-torsion over its own coefficient field. The conjugation
ambiguity lies in the abelian geometric stabilizer and disappears. -/
noncomputable section
open scoped Classical
namespace TwoMarked.Orbit
open Obstruction
variable {F : Type} [Field F] [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "ι" => (algebraMap F K)
variable {a b r s : F} {a' b' r' s' : AlgebraicClosure F}
    {B : Mat F} {g : G (AlgebraicClosure F)}

theorem conjugate_fixed (e : Extension a b r s a' b' r' s')
    (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (hg : g • B0 a' b' r' s' = (ι).mapMatrix B)
    {T : (weier a' b' r' s').toAffine.Point} (ht : T+T=0) (σ : K ≃ₐ[F] K) :
    γ F σ (g * inclusion T ht * g⁻¹) = g * inclusion T ht * g⁻¹ ↔ e.act σ T = T := by
  have hfix : (g⁻¹ * γ F σ g) • B0 a' b' r' s' = B0 a' b' r' s' := by
    have h := congrArg (χ F σ) hg
    rw [χ_smul, (χ_fixed_iff F _).mpr ⟨B0 a b r s,e.map_B0⟩ σ,
      (χ_fixed_iff F _).mpr ⟨B,rfl⟩ σ] at h
    rw [mul_smul,h,← hg,inv_smul_smul]
  obtain ⟨U,hu,he⟩ := (inclusion_stabilizer (e.delta hd) (e.separate hr) _).mp hfix
  have hσ : γ F σ g = g * inclusion U hu := inv_mul_eq_iff_eq_mul.mp he.symm
  have hσt : e.act σ T + e.act σ T = 0 := by rw [← map_add,ht,map_zero]
  have hc : inclusion U hu * inclusion (e.act σ T) hσt =
      inclusion (e.act σ T) hσt * inclusion U hu := by
    have hv : U+e.act σ T+(U+e.act σ T)=0 := by rw [add_add_add_comm,hu,hσt,add_zero]
    have hw : e.act σ T+U+(e.act σ T+U)=0 := by rw [add_comm _ U,hv]
    rw [← inclusion_add (e.delta hd) (e.separate hr) _ _ _ _ hv,
      ← inclusion_add (e.delta hd) (e.separate hr) _ _ _ _ hw]
    exact inclusion_congr (add_comm ..)
  rw [map_mul,map_mul,map_inv,hσ,e.act_inclusion hd hr _ _ ht hσt,
    mul_assoc g (inclusion U hu),hc,mul_inv_rev,← mul_assoc,
    ← mul_assoc g (inclusion _ hσt),mul_inv_cancel_right,
    mul_left_inj,mul_right_inj]
  exact ⟨inclusion_injective _ _ hσt ht,inclusion_congr⟩

theorem stab_card (e : Extension a b r s a' b' r' s')
    (hd : (weier a b r s).Δ ≠ 0) (hr : r + 2*s ≠ 0)
    (hg : g • B0 a' b' r' s' = (ι).mapMatrix B) :
    Nat.card (MulAction.stabilizer (G F) B) =
      Nat.card {U : (weier a b r s).toAffine.Point // U + U = 0} := by
  let S := MulAction.stabilizer (G F) B
  let T := {U : (weier a b r s).toAffine.Point // U + U = 0}
  have ht (P : T) : e.send P.val + e.send P.val = 0 := by
    rw [←map_add,P.property,map_zero]
  let H : T → G K := fun P => g * inclusion (e.send P.val) (ht P) * g⁻¹
  have hs (P : T) : ∃ m : S, G.map ι m.val = H P := by
    have hσ : ∀ σ, γ F σ (H P) = H P := fun σ =>
      (conjugate_fixed e hd hr hg (ht P) σ).mpr (e.act_send σ _)
    obtain ⟨m,hm⟩ := (γ_fixed_iff F _).mp hσ
    refine ⟨⟨m,MulAction.mem_stabilizer_iff.mpr ?_⟩,hm⟩
    have h : (ι).mapMatrix (m • B) = (ι).mapMatrix B := by
      rw [G.map_smul,hm,← hg]
      unfold H
      rw [mul_smul,inv_smul_smul,mul_smul,(inclusion_realizes _ _).fixes]
    exact Matrix.ext fun i j => (ι).injective (congrArg (fun M : Mat K => M i j) h)
  choose f hf using hs
  have hi : Function.Injective f := by
    intro P Q he
    have hh : H P = H Q := by rw [←hf,←hf,he]
    exact Subtype.ext (e.send_injective (inclusion_injective _ _ (ht P) (ht Q)
      (mul_left_cancel (mul_right_cancel hh))))
  have hu : Function.Surjective f := by
    intro m
    have hm : (g⁻¹ * G.map ι m.val * g) • B0 a' b' r' s' = B0 a' b' r' s' := by
      rw [mul_smul,hg,mul_smul,← G.map_smul,MulAction.mem_stabilizer_iff.mp m.property,
        ←hg,inv_smul_smul]
    obtain ⟨P,hp,he⟩ := (inclusion_stabilizer (e.delta hd) (e.separate hr) _).mp hm
    have hx : g * inclusion P hp * g⁻¹ = G.map ι m.val := by
      rw [he,←mul_assoc g, mul_inv_cancel_left,mul_inv_cancel_right]
    have hfix (σ) : e.act σ P = P := by
      apply (conjugate_fixed e hd hr hg hp σ).mp
      rw [hx]
      exact (γ_fixed_iff F _).mpr ⟨m.val,rfl⟩ σ
    obtain ⟨Q,rfl⟩ := LocalLift.descends_point e hfix
    have hq : Q+Q=0 := e.send_injective (by rw [map_add,hp,map_zero])
    exact ⟨⟨Q,hq⟩,Subtype.ext (G.map_injective ι (ι).injective ((hf _).trans hx))⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hu⟩).symm

private theorem stab_order_classical (hl : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hm : r+2*s ≠ 0) :
    Nat.card (MulAction.stabilizer (G F) B) = LocalMass.order (weier a b r s) := by
  let e := Extension.canonical a b r s
  obtain ⟨g,hg⟩ := (geometric_orbit (e.delta hd) (e.separate hm) (map_label_of_eq ι hl)).1
  rw [stab_card e hd hm hg,LocalMass.order]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro P
  rw [Submodule.mem_torsionBy_iff,two_smul]


theorem stab_order [d : DecidableEq F] (hl : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hm : r+2*s ≠ 0) :
    Nat.card (MulAction.stabilizer (G F) B) = LocalMass.order (weier a b r s) := by
  rw [stab_order_classical hl hd hm]
  congr 1

end TwoMarked.Orbit
#print axioms TwoMarked.Orbit.stab_order
