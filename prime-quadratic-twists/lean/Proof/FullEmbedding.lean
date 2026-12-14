import ClassPacket
import PrimeTwists.Unordered

/-!
# Embeddings of the full quadratic order

Transport the shell parametrization to unital ring homomorphisms on the full ring of
integers. The transport preserves the chosen half-generator and the unit-conjugacy relation.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField
open Orientations

/-- Identify the full order with the quadratic presentation at a specified parameter. -/
def Domain.orderAt (F : Domain) {a : ℤ} (ha : F.c = a) : 𝓞 F.K ≃ₐ[ℤ] CMOrder a := by
  subst a
  exact F.order

theorem Domain.orderAt_omega (F : Domain) {a : ℤ} (ha : F.c = a) :
    F.orderAt ha (F.order.symm QuadraticAlgebra.omega) = QuadraticAlgebra.omega := by
  subst a
  exact F.order.apply_symm_apply _

variable {D : ℤ} {m : ℕ} (H : Fundamental D m) (F : Domain)
  (h : F.c = CMWindow.c D m) (A : OrderLattice)

/-- Shell points parametrize all unital ring homomorphisms from the full ring of integers. -/
def fullEmbedding : A.Shell (D.natAbs * m) ≃ (𝓞 F.K →+* A.R) :=
  (H.embedding A).trans <|
    ((F.orderAt h).symm.arrowCongr (AlgEquiv.refl : A.R ≃ₐ[ℤ] A.R)).trans
      (RingHom.equivIntAlgHom (𝓞 F.K) A.R).symm

theorem fullEmbedding_apply (x : A.Shell (D.natAbs * m)) (z : 𝓞 F.K) :
    fullEmbedding H F h A x z = H.embedding A x (F.orderAt h z) := rfl

theorem fullEmbedding_omega (x : A.Shell (D.natAbs * m)) :
    fullEmbedding H F h A x (F.order.symm QuadraticAlgebra.omega) =
      H.embedding A x QuadraticAlgebra.omega := by
  rw [fullEmbedding_apply, F.orderAt_omega h]

theorem fullEmbedding_injective (x : A.Shell (D.natAbs * m)) :
    Function.Injective (fullEmbedding H F h A x) :=
  (order_hom_injective H.negative (H.embedding A x)).comp (F.orderAt h).injective

theorem fullEmbedding_related (x y : A.Shell (D.natAbs * m)) :
    (∃ u : A.Rˣ, ∀ z, fullEmbedding H F h A x z =
       (u : A.R) * fullEmbedding H F h A y z * ↑u⁻¹) ↔
      (Quotient.mk'' x : A.ShellOrbit (D.natAbs * m)) = Quotient.mk'' y := by
  rw [← H.related_iff A x y]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro z
    obtain ⟨w, rfl⟩ := (F.orderAt h).surjective z
    exact hu w
  · rintro ⟨u, hu⟩
    exact ⟨u, fun z => hu (F.orderAt h z)⟩

#print axioms fullEmbedding_omega
#print axioms fullEmbedding_injective
#print axioms fullEmbedding_related
end PrimeTwists.Canonical
