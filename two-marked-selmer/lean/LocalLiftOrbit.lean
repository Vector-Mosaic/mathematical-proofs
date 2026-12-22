import ObstructionRepresentative
import OrbitCoverClass
import QuarticTensorMap

/-! # From a soluble tensor to a point class

The cocycle of a geometric transporter from the zero section lands in the
two-torsion. Solubility makes this a coboundary in the group of points.
Twice the trivializing point descends, and any local construction from
its class modulo doubles gives the original orbit. -/
noncomputable section
open scoped Classical
open WeierstrassCurve.Affine
namespace TwoMarked.LocalLift
open Orbit Obstruction
variable {F : Type} [Field F] [CharZero F]
local notation "K" => AlgebraicClosure F
local notation "ι" => (algebraMap F K)
variable {a b r s : F} {a' b' r' s' : AlgebraicClosure F}

lemma descends_point (e : Extension a b r s a' b' r' s')
    {P : (weier a' b' r' s').toAffine.Point} (h : ∀ σ, e.act σ P = P) :
    ∃ Q, e.send Q = P := by
  rcases P with _ | ⟨x,y,H⟩
  · exact ⟨0,e.send.map_zero⟩
  have hxy (σ : K ≃ₐ[F] K) : σ x = x ∧ σ y = y := by
    obtain ⟨_,he⟩ := e.act_some σ x y H
    have hp := h σ
    rw [he,Point.some.injEq] at hp
    exact hp
  obtain ⟨u,rfl⟩ : x ∈ Set.range ι :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (hxy σ).1
  obtain ⟨v,rfl⟩ : y ∈ Set.range ι :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (hxy σ).2
  obtain ⟨_,he⟩ := e.send_some u v (e.send_nonsingular H)
  exact ⟨_,he⟩

lemma transporter_point (e : Extension a b r s a' b' r' s')
    (hd : (weier a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0)
    {B : Mat F} {g : Orbit.G K} (hg : g • B0 a' b' r' s' = (ι).mapMatrix B)
    (h : Soluble B) :
    ∃ P U, ∃ hu : U + U = e.send P, ∀ σ,
      g⁻¹ * γ F σ g = inclusion (e.act σ U - U) (e.twice hu σ) := by
  have ht (σ : K ≃ₐ[F] K) : ∃ T, ∃ ht : T+T=0, inclusion (a:=a') (b:=b')
      (r:=r') (s:=s') T ht = g⁻¹ * γ F σ g := by
    apply (inclusion_stabilizer (e.delta hd) (e.separate hm) _).mp
    have hg' := congrArg (χ F σ) hg
    rw [χ_smul, (χ_fixed_iff F _).mpr ⟨B0 a b r s,e.map_B0⟩ σ,
      (χ_fixed_iff F _).mpr ⟨B,rfl⟩ σ] at hg'
    rw [mul_smul,hg',← hg,inv_smul_smul]
  choose t hT hw using ht
  obtain ⟨U,hU⟩ := (Orbit.Cover.soluble_iff (e.delta hd) hg e.act (fun σ P =>
    Orbit.Cover.change_encode σ.toAlgHom.toRingHom (e.fixed σ).1 (e.fixed σ).2.1
      (e.act σ) (e.act_some σ) P) t hT
    (fun σ => inv_mul_eq_iff_eq_mul.mp (hw σ).symm)).mp h
  have hfix (σ) : e.act σ (U+U) = U+U := by
    rw [map_add,←sub_eq_zero,←sub_add_sub_comm,← hU,hT]
  obtain ⟨P,hP⟩ := descends_point e hfix
  exact ⟨P,U,hP.symm,fun σ => (hw σ).symm.trans (inclusion_congr (hU σ))⟩

theorem exists_class {B : Mat F} (hd : (E a b r s).Δ ≠ 0)
    (hm : r + 2*s ≠ 0) (hl : label B = (a,b,r,s)) (h : Soluble B) :
    ∃ P : (E a b r s).toAffine.Point, ∀ A, Represents P A → ∃ g : Orbit.G F, g • B = A := by
  let e := Extension.canonical a b r s
  obtain ⟨g,hg⟩ := (geometric_orbit (e.delta hd) (e.separate hm) (map_label_of_eq ι hl)).1
  obtain ⟨P,U,hu,hc⟩ := transporter_point e hd hm hg h
  refine ⟨P,fun A hA => ?_⟩
  obtain ⟨f,hf,hf'⟩ := e.rep hd hm hA hu
  exact same_cocycle hg hf (fun σ => (hc σ).trans (hf' σ).symm)

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.exists_class
