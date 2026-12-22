import IncidenceDegenerate
import IncidenceDegenerateScale
import IncidenceBorderChange
import IncidenceGeometricNormal
import IncidenceGeometricCritical

/-! # Arbitrary adapted frames give the same exceptional locus

Within each slot, first rescale the singular vector and the complementary
vector, then shift the complement parallel to the singular vector. The
zero of the bordered determinant survives both operations. -/

noncomputable section
namespace TwoMarked.Incidence.Geometric

variable {K : Type} [Field K] {x v w z : Frame K}

theorem Adapted.rebase (ha : Adapted v w) (hz : Adapted v z) :
    ∃ d s : Fin 4 → K, (∀ i, d i ≠ 0) ∧ z = Geometric.shift v (fun i j => d i * w i j) s := by
  refine ⟨fun i => wedge (v i) (z i) / wedge (v i) (w i),
    fun i => wedge (z i) (w i) / wedge (v i) (w i),
    fun i => div_ne_zero (hz i) (ha i),?_⟩
  funext i j
  unfold Geometric.shift
  field_simp [ha i]
  fin_cases j <;> unfold wedge <;> ring!

theorem Adapted.rescale {c : Fin 4 → K} (ha : Adapted v w) (hc : ∀ i, c i ≠ 0) :
    Adapted (fun i j => c i * v i j) w := by
  intro i
  have he : wedge (fun j => c i * v i j) (w i) = c i * wedge (v i) (w i) := by
    unfold wedge
    ring
  exact he.trans_ne (mul_ne_zero (hc i) (ha i))

theorem Unique.move {R : Type} [CommRing R] [Algebra R K] {B : Fin 16 → R}
    (hu : Unique B x) (hs : Singular B x) (hv : Singular B v) : Unique B v := by
  intro y hy i
  have hv' := hu v hv i
  have hy' := hu y hy i
  by_contra h
  apply hs.1 i
  funext j
  change x i j = 0
  apply (mul_eq_zero.mp (show x i j * wedge (v i) (y i) = 0 from ?_)).resolve_right h
  unfold wedge at hv' hy' ⊢
  fin_cases j
  · change x i 0 * _ = 0
    linear_combination v i 0 * hy' - y i 0 * hv'
  · change x i 1 * _ = 0
    linear_combination v i 1 * hy' - y i 1 * hv'

theorem degenerate_of_unique [CharZero K] {B : Tensor}
    (hs : Singular B x) (hu : Unique B x) (hv : Singular B v)
    (ha : Adapted v w) (hL : L B v w = 0) : B ∈ degenerateSet K := by
  obtain ⟨c,u,hc,hn⟩ := hv.exists_normal
  obtain ⟨d,s,hd,he⟩ := (ha.rescale hc).rebase hn.adapted
  have hv' := hv.scale hc
  have hL' : L B (fun i j => c i * v i j) u = 0 := by
    rw [he,hv'.L_shift]
    exact L_scale_zero B v w c d hd hL
  exact ⟨_,u,hv',hn,hv'.det_eq_zero hn.adapted ((hu.move hs hv).scale c) hL',hL'⟩

end TwoMarked.Incidence.Geometric

#print axioms TwoMarked.Incidence.Geometric.degenerate_of_unique
