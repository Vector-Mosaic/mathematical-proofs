import OrbitValidity
import GlueFixed

/-! When a weighted projective point is Galois-fixed, scaling a
nonzero weight-one coordinate to one yields a rational triple. -/
noncomputable section
namespace TwoMarked.Orbit.Cover
variable {K : Type} [Field K] [CharZero K] {B : Mat K}
local notation "E" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

omit [CharZero K] in
theorem change_fixed (p : Raw K) (σ : E ≃ₐ[K] E) :
    change σ.toAlgHom.toRingHom (change φ p) = change φ p :=
  raw_ext (funext fun _ => σ.commutes _) (σ.commutes _)

theorem descends {p : Raw E} (h : valid ((φ).mapMatrix B) p)
    (hf : ∀ σ : E ≃ₐ[K] E, equiv (change σ.toAlgHom.toRingHom p) p) :
    LocalLift.Soluble B := by
  obtain ⟨i,hi⟩ : ∃ i, p.row i ≠ 0 := by
    by_contra! hn
    exact h.1 (funext hn)
  let q := scale (p.row i)⁻¹ p
  have h₀ : q.row i = 1 := inv_mul_cancel₀ hi
  have hq : equiv q p := ⟨_,inv_ne_zero hi,rfl⟩
  have fix (σ : E ≃ₐ[K] E) : change σ.toAlgHom.toRingHom q = q := by
    obtain ⟨u,_,hu⟩ := ((hq.map σ.toAlgHom.toRingHom).trans (hf σ)).trans hq.symm
    have he := congrArg (fun z : Raw E => z.row i) hu
    simp only [change,scale,h₀,map_one,Pi.smul_apply,smul_eq_mul,mul_one] at he
    rw [hu,← he,scale_one]
  have hs (j : Fin 2) : q.row j ∈ Set.range φ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
      congrArg (fun w : Raw E => w.row j) (fix σ)
  have hv : q.value ∈ Set.range φ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => congrArg Raw.value (fix σ)
  choose w hw using hs
  obtain ⟨v,hv⟩ := hv
  apply soluble_iff_valid.mpr
  refine ⟨⟨w,v⟩,(valid.change_iff φ).mp ?_⟩
  rw [show change φ ⟨w,v⟩ = q from raw_ext (funext hw) hv]
  exact h.scale_by (inv_ne_zero hi)

end TwoMarked.Orbit.Cover
