import NodalLiftAlign
import GlueFixed

/-! The compact image Kₚ really is the group over the integral ring. -/

noncomputable section
open TwoMarked.Orbit
namespace TwoMarked.Glue

theorem coe_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := fun _ _ => Subtype.ext

theorem integral_eq_range (p : ℕ) [Fact p.Prime] :
    integral p = (G'.map (algebraMap ℤ_[p] ℚ_[p])).range := by
  ext g
  constructor
  · intro hg
    refine G'.lift_exists _ (coe_injective p) g fun i j k => ?_
    exact ⟨⟨g.val i j k,(mem_integral.mp hg i).1 j k⟩,rfl⟩
  · rintro ⟨v,rfl⟩
    exact NodalLift.integral_change v

theorem K_eq_range (p : ℕ) [Fact p.Prime] :
    K p = (G.map (algebraMap ℤ_[p] ℚ_[p])).range := by
  ext g
  rw [mem_K,integral_eq_range]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨project u,G.map_project _ _⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := project_surjective v
    exact ⟨_,⟨u,rfl⟩,(G.map_project _ _).symm⟩

def KEquiv (p : ℕ) [Fact p.Prime] : G ℤ_[p] ≃* ↥(K p) :=
  MulEquiv.ofBijective
    ((G.map (algebraMap ℤ_[p] ℚ_[p])).codRestrict (K p) fun g => by
      rw [K_eq_range]
      exact ⟨g,rfl⟩) (by
        refine ⟨fun _ _ h => G.map_injective _ (coe_injective p) (congrArg Subtype.val h),?_⟩
        rintro ⟨g,hg⟩
        rw [K_eq_range] at hg
        obtain ⟨v,rfl⟩ := hg
        exact ⟨v,rfl⟩)

@[simp] theorem KEquiv_apply {p : ℕ} [Fact p.Prime] (g : G ℤ_[p]) :
    (KEquiv p g).val = G.map (algebraMap ℤ_[p] ℚ_[p]) g := rfl

end TwoMarked.Glue

