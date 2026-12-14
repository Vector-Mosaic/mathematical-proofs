module

public import PrimeTwists.OrderCoordinates
public import PrimeTwists.OrderAction
public import PrimeTwists.OrderCentralizer

@[expose] public section

/-!
# Passing between embeddings and vector labels

A basic label is the tangent of the discriminant square root and
the action of the integral half-generator at all level prime powers.
The two embeddings in a conjugate pair have opposite tangents and
complementary actions at the level.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical
open Orientations OrientationCube CMWindow

structure Fundamental (δ : ℤ) (m : ℕ) : Prop where
  eq : 1 - 4 * c δ m = -((δ.natAbs*m : ℕ) : ℤ)
  negative : 1 - 4 * c δ m < -4
  sq : Squarefree (1 - 4 * c δ m)

variable {A : OrderLattice} {n p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
    [CharP K p] [Algebra (ZMod p) K] {δ : ℤ} {ε : ℤˣ}
    {H : Type} [CommGroup H] {D : Prescription GQ H}

theorem CMWindow.fund (W : CMWindow n δ ε p D) (m : Shell D) :
    Fundamental δ m.val := by
  refine ⟨?_,?_ ,?_⟩ <;> rw [W.discriminant m.property.1]
  · rw [disc, neg_mul, Int.natCast_mul]
  · exact (W.fundamental m).1
  · exact (W.fundamental m).2

namespace Fundamental
variable {m : ℕ} (d : Fundamental δ m)

include d in
theorem pos : 0 < δ.natAbs * m := by
  have h := d.negative
  rw [d.eq] at h
  omega

def embedding (A : OrderLattice) :
    A.Shell (δ.natAbs*m) ≃ (CMOrder (c δ m) →ₐ[ℤ] A.R) :=
  A.equiv d.pos _ d.eq d.negative

theorem omega (x : A.Shell (δ.natAbs*m)) :
    A.ι x.val = 2 * d.embedding A x QuadraticAlgebra.omega - 1 :=
  (A.equiv_omega d.pos _ d.eq d.negative x).symm

include d in
theorem centralizer (x : A.Shell (δ.natAbs*m)) :
    ∃ f : (CMOrder (c δ m))ˣ → A.Rˣ, Function.Injective f ∧
      ∀ g : A.Rˣ, g • x = x ↔ g ∈ Set.range f := by
  have hs : A.ι x.val ^ 2 = ((1 - 4 * c δ m : ℤ) : A.R) := by
    rw [A.square, A.shell_index x, d.eq, Int.cast_neg, Int.cast_natCast]
  obtain ⟨f,hf,h⟩ := unit_centralizer A.sizes d.negative d.sq _ hs
  exact ⟨f,hf,fun g => (A.smul_eq_iff g x).trans (h g)⟩

private theorem conjugate_value {R S : Type} [Ring R] [CommRing S]
    (f : R →+* S) (g : Rˣ) (x : R) :
    f ((g:R)*x*↑g⁻¹) = f x := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]

def read (F : LocalActions A n K) (x : A.Shell (δ.natAbs*m)) : K × Level.Values n :=
  (F.tangent (A.ι x.val),
   fun i => F.level i (d.embedding A x QuadraticAlgebra.omega))

theorem read_smul (F : LocalActions A n K) (g : A.Rˣ) (x : A.Shell (δ.natAbs*m)) :
    d.read F (g • x) = d.read F x := by
  apply Prod.ext
  · simp only [read, A.smul_apply, conjugate_value]
  · funext i
    simp only [read, embedding, A.equiv_smul_apply, conjugate_value]

theorem read_neg (F : LocalActions A n K) (x : A.Shell (δ.natAbs*m)) :
    d.read F (-x) = (-(d.read F x).1, 1 - (d.read F x).2) := by
  have hs : star (QuadraticAlgebra.omega : CMOrder (c δ m)) = 1 - QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext
    · change (0 : ℤ) + 1 * 1 = 1 - 0
      norm_num
    · change -(1 : ℤ) = 0 - 1
      norm_num
  apply Prod.ext
  · simp only [read, A.neg_val, map_neg]
  · funext i
    simp only [read, embedding, A.equiv_neg_apply, hs, map_sub, map_one, Pi.sub_apply,
      Pi.one_apply]

theorem read_neg_out (F : LocalActions A n K) (o : A.ShellOrbit (δ.natAbs*m)) :
    d.read F (-o).out = (-(d.read F o.out).1, 1 - (d.read F o.out).2) := by
  obtain ⟨g,hg⟩ := A.neg_out o
  rw [← hg, read_smul, read_neg]

end Fundamental

namespace LocalActions
variable [IsAlgClosed K] (F : LocalActions A n K) (W : CMWindow n δ ε p D) (b : TangentBasis p K)
    (m : Shell D)

theorem read_tag (x : A.Shell (δ.natAbs*m.val)) :
    W.decode b m.property.1 (F.tag W b m x) = (W.fund m).read F x :=
  Prod.ext (F.tangent_tag W b m x)
    (funext fun i => F.level_tag W b m x ((W.fund m).omega x) i)

theorem tag_invariant (g : A.Rˣ) (x : A.Shell (δ.natAbs*m.val)) :
    F.tag W b m (g • x) = F.tag W b m x := by
  apply W.decode_injective b m.property.1
  rw [F.read_tag, F.read_tag, Fundamental.read_smul]

end LocalActions

#print axioms Fundamental.centralizer
#print axioms Fundamental.read_neg_out
#print axioms LocalActions.tag_invariant
end PrimeTwists
