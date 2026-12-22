import CovolumePChart
import GlueRange

/-! # Exact inverse of the integral chart -/
noncomputable section
open Matrix Set Metric TwoMarked.Orbit TwoMarked.Jacobian.PadicVolume
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable {p : ℕ} [Fact p.Prime]

theorem slInteger_injective : Function.Injective (slInteger (p := p)) := by
  intro z w h
  apply Subtype.ext
  rw [← Jacobian.unchart_chart (first_nonzero z), ← slInteger_coe, h, slInteger_coe,
    Jacobian.unchart_chart (first_nonzero w)]

theorem slInteger_surjective (g : SL(2,ℤ_[p])) (hg : (red p).mapMatrix g.val = 1) :
    ∃ z, slInteger z = g := by
  have ha : red p (g.val 0 0) = 1 := by
    change (red p).mapMatrix g.val 0 0 = 1
    rw [hg]; rfl
  have hb : red p (g.val 0 1) = 0 := by
    change (red p).mapMatrix g.val 0 1 = 0
    rw [hg]; rfl
  have hc : red p (g.val 1 0) = 0 := by
    change (red p).mapMatrix g.val 1 0 = 0
    rw [hg]; rfl
  have hun := red_unit ha
  let m := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix g.val
  have hd : m.det = 1 := by rw [← RingHom.map_det,g.property,map_one]
  have h0 : m 0 0 ≠ 0 := (hun.map (algebraMap ℤ_[p] ℚ_[p])).ne_zero
  have h1 : ‖m 0 0‖ = 1 := by
    change ‖(g.val 0 0 : ℚ_[p])‖ = 1
    rw [PadicInt.norm_coe]
    exact PadicInt.isUnit_iff.mp hun
  have hz : Jacobian.unchart m ∈ tripleSource p := by
    intro i _
    fin_cases i
    · change (g.val 0 0 : ℚ_[p]) - 1 ∈ localDisc p
      rw [← PadicInt.coe_one, ← PadicInt.coe_sub, disc_mod,map_sub,ha,map_one,sub_self]
    · change m 0 1 / m 0 0 ∈ localDisc p
      have hm : m 0 1 ∈ localDisc p := (disc_mod (g.val 0 1)).mpr hb
      rw [localDisc,mem_closedBall,dist_zero_right] at hm ⊢
      rwa [norm_div,h1,div_one]
    · exact (disc_mod (g.val 1 0)).mpr hc
  let z := (⟨Jacobian.unchart m,hz⟩ : ↥(tripleSource p))
  refine ⟨z,Subtype.ext ?_⟩
  have he : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (slInteger z).val = m :=
    (slInteger_coe z).trans (Jacobian.chart_unchart h0 hd)
  ext i j
  exact congrArg (fun a : Orbit.Small ℚ_[p] => a i j) he

def projection (z : ↥(localSource p)) (i : Fin 4) : ↥(tripleSource p) :=
  ⟨z.val i,z.property i (mem_univ _)⟩

def principalElement (z : ↥(localSource p)) : principal p :=
  ⟨fun i => slInteger (projection z i), funext fun i => Subtype.ext (slInteger_mod (projection z i))⟩

theorem principal_bijective : Function.Bijective (principalElement (p := p)) := by
  constructor
  · intro z w h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (slInteger_injective (a₁ := projection z i) (a₂ := projection w i)
      (congrFun (congrArg Subtype.val h) i))
  · rintro ⟨g,hg⟩
    change reduce (red p) g = 1 at hg
    have hm (i) : (red p).mapMatrix (g i).val = 1 := by
      rw [← reduce_val, hg]
      rfl
    choose z hz using fun i => slInteger_surjective (g i) (hm i)
    exact ⟨⟨fun i => (z i).val,fun i _ => (z i).property⟩,Subtype.ext (funext hz)⟩

def effectiveElement (u : principal p) : effectivePrincipal p :=
  ⟨forget u.val,u.val,u.property,rfl⟩

theorem effective_bijective : Function.Bijective (effectiveElement (p := p)) := by
  constructor
  · intro a b h
    have he : forget a.val = forget b.val := congrArg Subtype.val h
    have hm : a.val⁻¹ * b.val ∈ principal p ⊓ forget.ker := by
      refine ⟨(principal p).mul_mem ((principal p).inv_mem a.property) b.property,?_⟩
      change forget (a.val⁻¹ * b.val) = 1
      rw [map_mul,map_inv,he,inv_mul_cancel]
    rw [signs_at_level,Subgroup.mem_bot,inv_mul_eq_one] at hm
    exact Subtype.ext hm
  · rintro ⟨_,⟨u,hu,rfl⟩⟩
    exact ⟨⟨u,hu⟩,rfl⟩

end TwoMarked.Covolume
