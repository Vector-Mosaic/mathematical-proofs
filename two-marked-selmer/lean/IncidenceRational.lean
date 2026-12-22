import IncidenceGeometricMap
import IncidenceRationalLine

/-! Descent of the unique geometric singular flag of an integral tensor.
A field automorphism preserves the equations, so uniqueness fixes all
four projective lines. Primitive integral bases are chosen independently;
the incidence and nonzero bordered determinant descend by injectivity. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric

variable {K : Type} [Field K] [CharZero K] [IsGalois ℚ K]

lemma primitive_frame (x : Frame K) (hx : ∀ i, x i ≠ 0)
    (hfix : ∀ (σ : K ≃ₐ[ℚ] K) i, x i 0 * σ (x i 1) - x i 1 * σ (x i 0) = 0) :
    ∃ (v w : Flags.Inputs) (c : Fin 4 → K), (∀ i, Flags.wedge (v i) (w i) = 1) ∧
      (∀ i, v i ≠ 0) ∧ Adapted (fun i j => (v i j : K)) (fun i j => (w i j : K)) ∧
      (∀ i, c i ≠ 0) ∧ (fun i j => (v i j : K)) = fun i j => c i * x i j := by
  choose v w hw hv using fun i => primitive_row (x i) (hx i) (fun σ => hfix σ i)
  choose c hc he using hv
  refine ⟨v,w,c,hw,?_,?_,hc,funext fun i => funext (he i)⟩
  · intro i h
    have hh := hw i
    simp [Flags.wedge,h] at hh
  · intro i
    have hw' : (v i 0 : K) * (w i 1 : K) - (v i 1 : K) * (w i 0 : K) = 1 := by
      exact_mod_cast hw i
    exact hw'.trans_ne one_ne_zero

/-- Apply over the algebraic closure of ℚ. The rational conditions feed
the bordered height estimate, while uniqueness remains geometric for
use in the exclusion of additional flags. -/
theorem primitive_basis (B : Tensor) {x : Frame K} (hs : Singular B x)
    (hu : Unique B x) (hL : ∀ v w : Frame K, Singular B v → Adapted v w → L B v w ≠ 0) :
    ∃ v w : Flags.Inputs,
      (∀ i, Flags.wedge (v i) (w i) = 1) ∧ (∀ i, v i ≠ 0) ∧
      Singular B (fun i j => (v i j : ℚ)) ∧
      L B (fun i j => (v i j : ℚ)) (fun i j => (w i j : ℚ)) ≠ 0 ∧
      Unique B (fun i j => (v i j : K)) := by
  have hfix (σ : K ≃ₐ[ℚ] K) : Same x (map σ.toRingEquiv.toRingHom x) :=
    hu _ ((singular_map_iff σ.toRingEquiv.toRingHom σ.injective B x).mpr hs)
  obtain ⟨v,w,c,hw,hv,hW,hc,heq⟩ := primitive_frame x hs.1 hfix
  let V : Frame K := fun i j => v i j
  let W : Frame K := fun i j => w i j
  change V = _ at heq
  have hV : Singular B V := heq.symm ▸ hs.scale hc
  let φ := algebraMap ℚ K
  let vr : Frame ℚ := fun i j => v i j
  let wr : Frame ℚ := fun i j => w i j
  have hvr : map φ vr = V := by funext i j; exact map_intCast φ (v i j)
  have hwr : map φ wr = W := by funext i j; exact map_intCast φ (w i j)
  refine ⟨v,w,hw,hv,?_,?_,?_⟩
  · exact (singular_map_iff φ φ.injective B vr).mp (hvr.symm ▸ hV)
  · intro h
    apply hL V W hV hW
    rw [← hvr,← hwr,← map_L]
    exact (congrArg φ h).trans (map_zero φ)
  · intro y hy i
    change wedge (V i) (y i) = 0
    rw [heq]
    have h := hu y hy i
    unfold wedge at h ⊢
    linear_combination c i * h

end TwoMarked.Incidence.Geometric
#print axioms TwoMarked.Incidence.Geometric.primitive_basis
