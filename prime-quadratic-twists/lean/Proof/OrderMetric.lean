import Endomorphisms
import PureModule
import RealGram
import IntegralMetric
import UnitOrders
import PureNorm
import GoodTorsion

/-!
# A trace-zero order lattice with its local norm forms

The input consists of integral endomorphisms, degree, an action on
torsion and the tangent action. The real lattice, its rank, parity,
grading and the two descriptions of the ternary norm are derived.
-/

noncomputable section
namespace PrimeTwists.Canonical.Order
open Module LatticeTheta
open scoped Classical

variable {m : ℕ} (A : Order m)

abbrev L := Canonical.pure A.R A.tr

def basisL : Basis (Fin 3) ℤ A.L := pureBasis A.tr A.tr_one A.basis

def innerForm : LinearMap.BilinForm ℤ A.L :=
  LinearMap.mk₂ ℤ (fun x y : A.L => -A.tr (x.val * y.val))
    (by intros; simp [add_mul, add_comm])
    (by intros; rw [Submodule.coe_smul_of_tower, smul_mul_assoc, map_zsmul, smul_neg])
    (by intros; simp [mul_add, add_comm])
    (by intros; rw [Submodule.coe_smul_of_tower, mul_smul_comm, map_zsmul, smul_neg])

theorem inner_symm (x y : A.L) : A.innerForm x y = A.innerForm y x :=
  congrArg Neg.neg (A.cyclic x.val y.val)

def length (x : A.L) := A.deg x.val

theorem inner_self (x : A.L) : A.innerForm x x = 2 * A.length x := by
  have he := A.identity x.val
  rw [((pure_mem A.tr x.val).mp x.property).1, Int.cast_zero, zero_mul, sub_zero] at he
  change - A.tr (x.val * x.val) = _
  rw [← sq, eq_neg_of_add_eq_zero_left he, map_neg, neg_neg,
    ← zsmul_one, map_zsmul, A.tr_one, zsmul_eq_mul, mul_comm]
  rfl

theorem length_pos (x : A.L) (hx : x ≠ 0) : 0 < A.length x :=
  A.pos x.val (fun h => hx (Subtype.ext h))

def metric : Metric A.L A.length :=
  latticeOfGram A.basisL A.length A.innerForm A.inner_self
    (real_gram _ (gram_symm _ _ A.inner_symm) (gram_pos _ _ _ A.inner_self A.length_pos))

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (hp : 3 < p) (t : A.R →+* k)

def lattice : OrderLattice where
  R := A.R
  fin := (unit_orders hp t A.tr A.deg A.identity A.pos A.unit A.diff).choose
  sizes := (unit_orders hp t A.tr A.deg A.identity A.pos A.unit A.diff).choose_spec
  V := A.metric.V
  N := A.metric.N
  hN := A.metric.even
  ι := A.L.subtype.toAddMonoidHom.comp A.metric.equiv.toAddMonoidHom
  inj := Subtype.val_injective.comp A.metric.equiv.injective
  tr := A.tr
  deg := A.deg
  identity := A.identity
  range := by
    intro y
    rw [← pure_mem]
    constructor
    · rintro ⟨x, rfl⟩
      exact (A.metric.equiv x).property
    · intro hy
      obtain ⟨x,hx⟩ := A.metric.equiv.surjective ⟨y,hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  degree := A.metric.deg

def action (r : ℕ) [Fact r.Prime] (hr : ¬ r ∣ m) :
    OrderTate (A.lattice hp t) r where
  rep := A.rep r hr
  trace := A.trace hr
  det := A.det r hr
  deg_unit := A.unit

def gram (h2 : 2 ∣ m) : GramData (A.lattice hp t).N m where
  basis := A.basisL.map A.metric.equiv.symm
  two := h2
  rational := rational_norm (A.lattice hp t) (A.basisL.map A.metric.equiv.symm)
  split := by
    intro r hr hm
    have : Fact r.Prime := ⟨hr⟩
    exact split_norm _ _ (fun h => hm (h.symm ▸ h2)) (A.action hp t r hm) (A.full r hm)

#print axioms metric
#print axioms lattice
#print axioms gram
end PrimeTwists.Canonical.Order
