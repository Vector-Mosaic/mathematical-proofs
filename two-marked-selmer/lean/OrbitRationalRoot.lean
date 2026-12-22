import OrbitBranch
import GlueFixed
import QuarticTensorMap

/-! A rational branch fixes a unique geometric transporter in the
effective group, hence a rational one. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [CharZero K] {a b r s : K}
local notation "E" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem descends_transporter {B : Mat K} {v : Fin 2 → K}
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0)
    (hv : v ≠ 0) (f : G' E)
    (hf : f • (φ).mapMatrix (B0 a b r s) = (φ).mapMatrix B)
    (he : ((fun j => φ (v j)) ᵥ* f.val 0) 0 = 0) :
    ∃ g : G K, g • B0 a b r s = B := by
  have hs : ∀ σ, γ K σ (project f) = project f := by
    intro σ
    rw [γ_apply,G.map_project]
    have hd' : (weier (φ a) (φ b) (φ r) (φ s)).Δ ≠ 0 := by
      rw [← map_weier_delta]
      exact (map_ne_zero _).mpr hd
    have hr' : φ r + 2 * φ s ≠ 0 := by
      simpa only [map_mul,map_add,map_ofNat] using (map_ne_zero φ).mpr hr
    have hv' : (fun j => φ (v j)) ≠ 0 := by
      intro h
      exact hv (funext fun j => (map_eq_zero φ).mp (congrFun h j))
    apply marked_unique hd' hr' _ hv' _ he
    · rw [← map_B0]
      have h0 := (χ_fixed_iff K _).mpr ⟨B0 a b r s,rfl⟩ σ
      have h₁ := congrArg (χ K σ) hf
      rw [show f • _ = project f • (φ).mapMatrix (B0 a b r s) from rfl,
        χ_smul,h0, (χ_fixed_iff K _).mpr ⟨B,rfl⟩ σ,γ_apply,G.map_project,project_smul] at h₁
      exact h₁.trans hf.symm
    · simp only [vecMul,dotProduct,Fin.sum_univ_two] at he ⊢
      change φ (v 0) * σ (f.val 0 0 0) + φ (v 1) * σ (f.val 0 1 0) = 0
      change φ (v 0) * f.val 0 0 0 + φ (v 1) * f.val 0 1 0 = 0 at he
      simpa only [map_add,map_mul,map_zero,AlgEquiv.commutes] using congrArg σ he
  obtain ⟨g,hg⟩ := (γ_fixed_iff K _).mp hs
  refine ⟨g,?_⟩
  have ha : (φ).mapMatrix (g • B0 a b r s) = (φ).mapMatrix B := by
    rw [G.map_smul,hg,project_smul,hf]
  ext i j
  exact (φ).injective (congrArg (fun M : Mat E => M i j) ha)

theorem zero_iff_root {B : Mat K} (hl : label B = (a,b,r,s))
    (hd : (weier a b r s).Δ ≠ 0) (hr : r+2*s ≠ 0) :
    (∃ g : G K, g • B0 a b r s = B) ↔ HasRoot B 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    apply HasRoot.smul
    refine ⟨![0,1],fun h => one_ne_zero (α := K) (congrFun h 1),?_⟩
    rw [quarticOf_B0]
    simp [eval,cubicForm]
  · rintro ⟨v,hv,he⟩
    have hd' : (weier (φ a) (φ b) (φ r) (φ s)).Δ ≠ 0 := by
      rw [← map_weier_delta]
      exact (map_ne_zero _).mpr hd
    have hr' : φ r + 2 * φ s ≠ 0 := by
      simpa only [map_mul,map_add,map_ofNat] using (map_ne_zero φ).mpr hr
    have hh : eval (quarticOf ((φ).mapMatrix B) 0) (φ (v 0)) (φ (v 1)) = 0 := by
      rw [← map_quarticOf]
      simpa only [Q.map,eval,map_add,map_mul,map_pow,map_zero] using congrArg φ he
    obtain ⟨f,hf,hv'⟩ := marked_transporter hd' hr' (map_label_of_eq φ hl)
      (fun i => φ (v i)) hh
    exact descends_transporter hd hr hv f (by rw [map_B0]; exact hf) hv'

end TwoMarked.Orbit
