import EmbeddingClasses

/-!
# Specialization from the classification of integral CM actions

The differential is computed using a single embedding of each field
into the same algebraic closure as the class points. The geometric
hypothesis does not refer to a factorization of the discriminant.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors WeierstrassCurve OrderTate
open CMWindow Matrix Orientations
variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p} {n : ℕ}
    {P : SpecialFibre n s} {F : Domain} {D : ℤ} {m : ℕ} {H : Fundamental D m}
    {ι : F.K →ₐ[ℚ] Tate.K} {X : Packet n F → Tate.Points B.model}

namespace Setting
variable (W : Setting P H F ι) (L : Classification P F (residue s F ι) X)

theorem plane_theta (o : W.Source) (j : ↥D.natAbs.primeFactors) :
    planeAction (W.typed o) j.val (away W.hd j) F.theta =
      (W.M.tate o.val.1 j).red (H.embedding (W.M.A o.val.1)
        o.val.2.out QuadraticAlgebra.omega) := by
  exact congrArg (W.M.tate o.val.1 j).red (W.typed_omega o)

def atModel (hD : D ∣ NumberField.discr F.K)
    (hi : legendreSym p (1 - 4 * F.c) = -1) : AtModel W.M H F X where
  t := root s F ι
  root := by rw [root_sq, W.hc]
  distinct := root_distinct s F ι hi
  param := W.param L
  action := W.level_read L.lab
  specialize o := L.image _ (W.typed o)
  transport := by
    intro I hgood hp o o' he ho ho' j
    have hd : j.val ∣ (NumberField.discr F.K).natAbs :=
      (Nat.dvd_of_mem_primeFactors j.property).trans (Int.natAbs_dvd_natAbs.mpr hD)
    have h := L.isogeny I hgood hp _ _ (W.typed o) (W.typed o') he ho ho' j.val (away W.hd j) hd
    refine ⟨h.choose, ?_, ?_⟩
    · intro v
      have hf := h.choose_spec.1 F.theta v
      rw [W.plane_theta o' j, W.plane_theta o j] at hf
      exact hf
    · intro v w
      rw [Int.cast_natCast]
      exact h.choose_spec.2 v w
end Setting

/-- One fixed characteristic-zero CM type per quadratic field. -/
abbrev Types := ∀ F : Domain, F.K →ₐ[ℚ] Tate.K

/-- The split level and nonsquare reduction conditions on the actual
field discriminant. -/
def SplitField (n : ℕ) (F : Domain) : Prop :=
  NumberField.discr F.K < -4 ∧ localClass n.primeFactors 1 (NumberField.discr F.K)

/-- The geometric hypothesis on the images of individual CM pairs. -/
def ReductionAt (B : ShortCurve) (τ : Types) (X : Images) : Prop :=
  ∃ b : ℕ, b ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p),
    p.Coprime b → p.Coprime (conductor B) → 3 < p →
    ∃ P : SpecialFibre (conductor B) s, ∀ F : Domain, SplitField (conductor B) F →
      legendreSym p (NumberField.discr F.K) = -1 →
      Nonempty (Classification P F (residue s F (τ F)) (fun u => X B F u.1 u.2))

abbrev ReductionLaw (τ : Types) (X : Images) : Prop := ∀ B, ReductionAt B τ X

theorem geometry_at {X : Images} {τ : Types} (g : ReductionAt B τ X) : GeometryAt B X := by
  obtain ⟨b,hb,hb'⟩ := g
  refine ⟨b,hb,?_⟩
  intro p hp s hc hn h3
  obtain ⟨P,hP⟩ := hb' p s hc hn h3
  refine ⟨P,?_⟩
  intro D hd m d he h hi H F hF
  have heq : NumberField.discr F.K = disc D m := hF.trans (pair_disc h he).symm
  have hS : SplitField (conductor B) F := by
    rw [SplitField, hF]
    exact ⟨h.imag,h.split⟩
  obtain ⟨L⟩ := hP F hS (by rwa [heq])
  have W : Setting P H F (τ F) := ⟨h3, conductor_ne B, hd, by rw [Domain.c, heq, c]⟩
  have hr : 1-4*F.c = disc D m := by
    rw [W.hc, H.eq, disc, neg_mul, Int.natCast_mul]
  exact ⟨W.atModel L (by rw [hF]; exact dvd_mul_right _ _) (by rwa [hr])⟩

theorem geometry {X : Images} {τ : Types} (g : ReductionLaw τ X) : Geometry X :=
  fun B => geometry_at (g B)

#print axioms Setting.atModel
#print axioms geometry
end PrimeTwists.Canonical
