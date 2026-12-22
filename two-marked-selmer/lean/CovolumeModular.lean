import CovolumeHaar
import CovolumeUnfold

/-!
# The modular covolume

SL₂(ℤ) acts by left multiplication. Its two central signs are separated
on the angular fibre. All possible overlaps lie above the null boundary.
-/
noncomputable section
open Matrix UpperHalfPlane MeasureTheory Set Real
open scoped MatrixGroups Modular ENNReal Pointwise
namespace TwoMarked.Covolume

def includeZ : SL(2,ℤ) →* SL(2,ℝ) := SpecialLinearGroup.map (algebraMap ℤ ℝ)

scoped instance : MulAction SL(2,ℤ) SL(2,ℝ) := MulAction.compHom _ includeZ

scoped instance : Countable SL(2,ℤ) := by
  let f : SL(2,ℤ) → Fin 2 → Fin 2 → ℤ := fun g i j => g i j
  have hf : Function.Injective f := fun _ _ h =>
    SpecialLinearGroup.ext _ _ fun i j => congrFun (congrFun h i) j
  exact hf.countable

theorem translate_eq (γ : SL(2,ℤ)) (g : SL(2,ℝ)) : γ • g = includeZ γ * g := rfl

theorem modular_preserves (γ : SL(2,ℤ)) :
    MeasurePreserving (fun g : SL(2,ℝ) => γ • g) slHaar slHaar :=
  left_preserves (includeZ γ)

scoped instance : MeasurableConstSMul SL(2,ℤ) SL(2,ℝ) :=
  ⟨fun γ => (modular_preserves γ).measurable⟩

instance : SMulInvariantMeasure SL(2,ℤ) SL(2,ℝ) slHaar :=
  ⟨fun γ _ hs => (modular_preserves γ).measure_preimage hs.nullMeasurableSet⟩

theorem translate_I (γ : SL(2,ℤ)) (g : SL(2,ℝ)) :
    (γ • g) • I = γ • (g • I) := by
  rw [translate_eq, mul_smul]
  have he (z : ℍ) : includeZ γ • z = γ • z := by
    rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rfl
  exact he _

theorem neg_one_translate (g : SL(2,ℝ)) :
    (-1 : SL(2,ℤ)) • g = -g := by
  rw [translate_eq, show includeZ (-1) = -1 from ?_, neg_one_mul]
  apply SpecialLinearGroup.ext
  intro i j
  change algebraMap ℤ ℝ (-((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)) =
    -((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  simp [Matrix.one_apply]

theorem frame_neg (g : SL(2,ℝ)) :
    frame.symm (-g) = ((frame.symm g).1, (π : Turn) + (frame.symm g).2) := by
  apply frame.injective
  rw [frame.apply_symm_apply, frame_mk, spin_add, spin_pi, neg_one_mul, mul_neg,
    ← frame_mk, Prod.mk.eta, frame.apply_symm_apply]

theorem translate_cover (g : SL(2,ℝ)) : ∃ γ : SL(2,ℤ), γ • g ∈ realDomain := by
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd (g • I)
  have hz : (frame.symm (γ • g)).1 ∈ 𝒟 := by rw [frame_fst, translate_I]; exact hγ
  by_cases hh : (frame.symm (γ • g)).2 ∈ half
  · exact ⟨γ, hz,hh⟩
  · refine ⟨(-1 : SL(2,ℤ)) * γ,?_⟩
    rw [mul_smul, neg_one_translate, realDomain, mem_preimage, frame_neg]
    exact ⟨hz,(antipode_half _).2 hh⟩

theorem translate_unique {g : SL(2,ℝ)} {γ : SL(2,ℤ)}
    (hg : g ∈ realDomain) (hi : g • I ∈ 𝒟ᵒ) (hγ : γ • g ∈ realDomain) : γ = 1 := by
  have hd : (frame.symm (γ • g)).1 ∈ 𝒟 := hγ.1
  rw [frame_fst, translate_I] at hd
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hi hd with h|h
  · exact h
  · subst γ
    have ha : (frame.symm ((-1 : SL(2,ℤ)) • g)).2 ∈ half := hγ.2
    rw [neg_one_translate, frame_neg] at ha
    exact absurd hg.2 ((antipode_half _).mp ha)

theorem modular_domain : IsFundamentalDomain SL(2,ℤ) realDomain slHaar := by
  refine IsFundamentalDomain.mk'' realDomain_measurable.nullMeasurableSet
    (Filter.Eventually.of_forall translate_cover) ?_
    (fun γ => (modular_preserves γ).quasiMeasurePreserving)
  intro γ hγ
  refine measure_mono_null ?_ exceptional_null
  intro g hg
  obtain ⟨ht,hg⟩ := hg
  have hbase : (frame.symm g).1 ∈ 𝒟 := hg.1
  rw [frame_fst] at hbase
  refine ⟨hbase, fun hi => hγ ?_⟩
  exact inv_eq_one.mp (translate_unique hg hi (mem_smul_set_iff_inv_smul_mem.mp ht))

theorem modular_covolume : covolume SL(2,ℤ) SL(2,ℝ) slHaar = ENNReal.ofReal (π^2/6) := by
  rw [modular_domain.covolume_eq_volume slHaar, realDomain_mass]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.modular_covolume
