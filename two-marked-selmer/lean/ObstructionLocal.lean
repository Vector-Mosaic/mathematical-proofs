import ObstructionPlane

/-!
# Local splittings imply a nonzero singular fixed matrix
-/

noncomputable section
open TwoMarked.Selmer
namespace TwoMarked.Obstruction.Slot

abbrev inc (F : Type) [Field F] [CharZero F] := (embedding F).toRingHom
abbrev loc {F : Type} [Field F] (τ : LocalGroup F) := τ.toRingEquiv.toRingHom

/-- Triviality of the local projective cocycle. -/
def Splits (s : Slot) (F : Type) [Field F] [CharZero F] : Prop :=
  ∃ U : M₂ (AlgebraicClosure F), IsUnit U.det ∧
    ∀ τ : LocalGroup F, ∃ d : AlgebraicClosure F, d ≠ 0 ∧
      U * (inc F).mapMatrix (s.c (restrict F τ)) = d • (loc τ).mapMatrix U

variable {F : Type} [Field F] [CharZero F] {s : Slot}

lemma descends {U : M₂ (AlgebraicClosure F)} (hu : IsUnit U.det)
    (hs : ∀ τ : LocalGroup F, ∃ d : AlgebraicClosure F, d ≠ 0 ∧
      U * (inc F).mapMatrix (s.c (restrict F τ)) = d • (loc τ).mapMatrix U)
    {X : M₂ K} (hx : s.Fixed X) :
    ∃ Y : M₂ F, (algebraMap F (AlgebraicClosure F)).mapMatrix Y * U = U * (inc F).mapMatrix X := by
  let Z := U * (inc F).mapMatrix X * U⁻¹
  have he : Z * U = U * (inc F).mapMatrix X := by
    unfold Z
    rw [mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  have hfix (τ : LocalGroup F) : (loc τ).mapMatrix Z = Z := by
    have h1 : IsUnit ((loc τ).mapMatrix U).det := by
      rw [← RingHom.map_det]
      exact hu.map _
    have hx' : (inc F).mapMatrix X * (inc F).mapMatrix (s.c (restrict F τ)) =
        (inc F).mapMatrix (s.c (restrict F τ)) * (loc τ).mapMatrix ((inc F).mapMatrix X) := by
      rw [← map_mul,hx _,map_mul]
      congr 1
      ext i j
      exact restrict_apply F τ _
    obtain ⟨d,hd,hU⟩ := hs τ
    apply cancel_right h1
    rw [← map_mul,he,map_mul]
    apply smul_right_injective _ hd
    dsimp only
    rw [← Matrix.smul_mul,← Matrix.mul_smul Z,← hU,← mul_assoc Z,he,mul_assoc,mul_assoc,hx']
  have hentry (i j : Fin 2) : ∃ y : F, algebraMap F (AlgebraicClosure F) y = Z i j :=
    fixed_value fun τ => congrArg (fun w : M₂ (AlgebraicClosure F) => w i j) (hfix τ)
  choose Y hY using hentry
  have hYZ : (algebraMap F (AlgebraicClosure F)).mapMatrix (Matrix.of Y) = Z := Matrix.ext hY
  exact ⟨Matrix.of Y,by rw [hYZ,he]⟩

lemma local_point (hs : s.Splits F) {X Y : M₂ K} (hX : s.Fixed X) (hY : s.Fixed Y)
    (htX : X.trace = 0) (htY : Y.trace = 0) (htXY : (X*Y).trace = 0)
    {a b : ℚ} (ha : (a : K) = -X.det) (hb : (b : K) = -Y.det) :
    Soluble (a : F) (b : F) := by
  obtain ⟨U,hu,hs⟩ := hs
  obtain ⟨A,hA⟩ := descends hu hs hX
  obtain ⟨B,hB⟩ := descends hu hs hY
  have hAB : (algebraMap F (AlgebraicClosure F)).mapMatrix (A*B) * U =
      U * (inc F).mapMatrix (X*Y) := by
    rw [map_mul,mul_assoc,hB,← mul_assoc,hA,mul_assoc,map_mul]
  have ht {M : M₂ F} {N : M₂ K}
      (h : (algebraMap F (AlgebraicClosure F)).mapMatrix M * U = U * (inc F).mapMatrix N)
      (ht : N.trace = 0) : M.trace = 0 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [← map_trace,trace_similar hu h,map_trace,ht,map_zero,map_zero]
  have hd {M : M₂ F} {N : M₂ K} {q : ℚ}
      (h : (algebraMap F (AlgebraicClosure F)).mapMatrix M * U = U * (inc F).mapMatrix N)
      (hq : (q : K) = -N.det) : (q : F) = -M.det := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_neg,RingHom.map_det,det_similar hu h,← RingHom.map_det,← map_neg,
      ← hq,map_ratCast,map_ratCast]
  rw [hd hA ha, hd hB hb]
  exact concrete_soluble A B (ht hA htX) (ht hB htY) (ht hAB htXY)

theorem singular (s : Slot) (real : s.Splits ℝ)
    (padic : ∀ p : ℕ, ∀ _ : Fact p.Prime, s.Splits ℚ_[p]) :
    ∃ N : M₂ K, s.Fixed N ∧ N ≠ 0 ∧ N.det = 0 := by
  obtain ⟨X,Y,hX,hY,hx,hy,htX,htY,htXY⟩ := s.generators
  by_cases hdX : X.det = 0
  · exact ⟨X,hX,hx,hdX⟩
  by_cases hdY : Y.det = 0
  · exact ⟨Y,hY,hy,hdY⟩
  obtain ⟨a,ha⟩ := hX.norm
  obtain ⟨b,hb⟩ := hY.norm
  obtain ⟨x,y,z,he,hne⟩ := conic a b (local_point real hX hY htX htY htXY ha hb)
    (fun p hp => local_point (padic p hp) hX hY htX htY htXY ha hb)
  refine ⟨_,hX.plane hY x y z,?_,?_⟩
  · intro hz
    have hv := plane_zero htX htY htXY hdX hdY hz
    simp only [Rat.cast_eq_zero] at hv
    tauto
  · have hk : (x : K)^2 = (a : K)*y^2 + (b : K)*z^2 := by exact_mod_cast he
    rw [det_plane htX htY htXY,hk,ha,hb]
    ring

end TwoMarked.Obstruction.Slot

#print axioms TwoMarked.Obstruction.Slot.singular
