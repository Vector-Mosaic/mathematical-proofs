import Selmer

/-!
# Independence of the local embedding

For embeddings ι, κ of the algebraic numbers into the same local closure, write
κ = ι ∘ σ. The two localizations of a crossed homomorphism z then differ by
the coboundary of ι_* z(σ). In particular the *same* local witness, translated
by this point, works simultaneously for every local Galois element.
-/

noncomputable section
open scoped Classical
open WeierstrassCurve.Affine

namespace TwoMarked.Selmer

variable {F : Type} [Field F] [CharZero F] {x : Label}
variable (ι κ : K →ₐ[ℚ] AlgebraicClosure F)

/-- Restriction along a specified embedding. -/
def restrictAlong (τ : LocalGroup F) : G :=
  letI : Algebra K (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  (τ.restrictScalars ℚ).restrictNormal K

theorem restrictAlong_apply (τ : LocalGroup F) (a : K) :
    ι (restrictAlong ι τ a) = τ (ι a) := by
  let : Algebra K (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) K a

def pushAlong (x : Label) : Points x K →+ Points x (AlgebraicClosure F) :=
  Point.map (W' := (model x).toAffine) ι

/-- The local triviality condition with the embedding left as an argument. -/
def TrivialAlong (z : Cochain x) : Prop :=
  ∃ P : Points x (AlgebraicClosure F), ∀ τ : LocalGroup F,
    pushAlong ι x (z (restrictAlong ι τ)) = localAct F x τ P - P

theorem embeddings_conjugate : ∃ σ : G, ι.comp σ.toAlgHom = κ := by
  let : Algebra K (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  exact ⟨κ.restrictNormal' K, AlgHom.ext (κ.restrictNormal_commutes K)⟩

theorem restrictAlong_conjugate {σ : G} (hσ : ι.comp σ.toAlgHom = κ) (τ : LocalGroup F) :
    σ * restrictAlong κ τ = restrictAlong ι τ * σ := by
  have h (a : K) : ι (σ a) = κ a := DFunLike.congr_fun hσ a
  refine AlgEquiv.ext fun a => ι.injective ?_
  change ι (σ (restrictAlong κ τ a)) = ι (restrictAlong ι τ (σ a))
  rw [h, restrictAlong_apply, restrictAlong_apply, h]

theorem pushAlong_equivariant (τ : LocalGroup F) (P : Points x K) :
    pushAlong ι x (act x (restrictAlong ι τ) P) = localAct F x τ (pushAlong ι x P) := by
  have h : ι.comp (restrictAlong ι τ).toAlgHom = (τ.restrictScalars ℚ).toAlgHom.comp ι :=
    AlgHom.ext (restrictAlong_apply ι τ)
  unfold pushAlong act localAct
  rw [Point.map_map, Point.map_map, h]

/-- Explicit change of the local cocycle, before quotienting by coboundaries. -/
theorem localization_change {z : Cochain x} (hz : z ∈ cocycles x)
    {σ : G} (hσ : ι.comp σ.toAlgHom = κ) (τ : LocalGroup F) :
    pushAlong κ x (z (restrictAlong κ τ)) = pushAlong ι x (z (restrictAlong ι τ)) +
      (localAct F x τ (pushAlong ι x (z σ)) - pushAlong ι x (z σ)) := by
  have hpush (P : Points x K) : pushAlong ι x (act x σ P) = pushAlong κ x P := by
    unfold pushAlong act
    rw [Point.map_map, hσ]
  have h := congrArg (fun ρ => pushAlong ι x (z ρ)) (restrictAlong_conjugate ι κ hσ τ)
  rw [hz.2.2, hz.2.2, map_add, map_add, hpush, pushAlong_equivariant] at h
  rw [← add_sub_assoc, ← h]
  abel

theorem TrivialAlong.change {z : Cochain x} (hz : z ∈ cocycles x)
    (h : TrivialAlong ι z) : TrivialAlong κ z := by
  obtain ⟨σ,hσ⟩ := embeddings_conjugate ι κ
  obtain ⟨P,hP⟩ := h
  refine ⟨P + pushAlong ι x (z σ), fun τ => ?_⟩
  rw [localization_change ι κ hz hσ, hP, map_add]
  abel

theorem trivialAlong_iff {z : Cochain x} (hz : z ∈ cocycles x) :
    TrivialAlong ι z ↔ TrivialAlong κ z :=
  ⟨TrivialAlong.change ι κ hz, TrivialAlong.change κ ι hz⟩

/-- The condition in the Selmer count agrees with any chosen embedding. -/
theorem trivialAt_iff_embedding {z : Cochain x} (hz : z ∈ cocycles x) :
    z ∈ trivialAt F x ↔ TrivialAlong ι z :=
  trivialAlong_iff (embedding F) ι hz

theorem trivialAt_iff_all_embeddings {z : Cochain x} (hz : z ∈ cocycles x) :
    z ∈ trivialAt F x ↔ ∀ j : K →ₐ[ℚ] AlgebraicClosure F, TrivialAlong j z :=
  ⟨fun h j => (trivialAt_iff_embedding j hz).mp h, fun h => h (embedding F)⟩

/-- One can quantify over all embeddings at the real place and at every prime
without altering the numerator of the Selmer quotient. -/
theorem everywhere_iff_all_embeddings {z : Cochain x} :
    z ∈ everywhere x ↔ z ∈ cocycles x ∧
      (∀ j : K →ₐ[ℚ] AlgebraicClosure ℝ, TrivialAlong j z) ∧
      ∀ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩
                        ∀ j : K →ₐ[ℚ] AlgebraicClosure (Padic p.val), TrivialAlong j z := by
  simp only [everywhere, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
  constructor
  · rintro ⟨⟨hz,hreal⟩,hp⟩
    refine ⟨hz,(trivialAt_iff_all_embeddings hz).mp hreal,fun p => ?_⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact (trivialAt_iff_all_embeddings (F := Padic p.val) hz).mp (hp p)
  · rintro ⟨hz,hreal,hp⟩
    refine ⟨⟨hz,hreal (embedding ℝ)⟩,fun p => ?_⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact hp p (embedding (Padic p.val))

end TwoMarked.Selmer

#print axioms TwoMarked.Selmer.trivialAt_iff_embedding
#print axioms TwoMarked.Selmer.everywhere_iff_all_embeddings
