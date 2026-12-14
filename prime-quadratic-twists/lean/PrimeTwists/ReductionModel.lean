module

public import PrimeTwists.EmbeddingTags
public import PrimeTwists.OrderTate

@[expose] public section

/-!
# One set of orders for every allowed index

The geometric model is chosen before the signature modulus and before
any theta series. Its orders, Tate actions and local cyclic actions have
no index or orientation parameter. Construct the same norm lattices and
the same signs for both the vector sum and the embedded CM points.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve OrderTate
open Orientations OrientationCube CMWindow LatticeTheta

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime]

/-- Integral order and action data of the supersingular pairs. The
prime support of the local split condition is just 2, n and p. -/
structure ReductionModel (n : ℕ) (δ : ℤ) (s : Fibre B p) where
  level_ne : n ≠ 0
  I : Type
  [fin : Fintype I]
  i₀ : I
  A : I → OrderLattice
  norm : ∀ i, GramData (A i).N (2*n*p)
  localAction : ∀ i, LocalActions (A i) n s.field
  tate : ∀ i, OrderTate.Charts (A i) δ
  point : I → s.small

attribute [instance] ReductionModel.fin

namespace ReductionModel
variable {s : Fibre B p} {n : ℕ} {δ : ℤ} {ε : ℤˣ} {H : Type} [CommGroup H]
    {D : Prescription GQ H} (M : ReductionModel n δ s) (W : CMWindow n δ ε p D)
    (b : TangentBasis p s.field)

abbrev Vectors (m : ℕ) (i : M.I) := (M.A i).Shell (δ.natAbs*m)
abbrev Orbits (m : ℕ) := (i : M.I) × (M.A i).ShellOrbit (δ.natAbs*m)
def opposite {m : ℕ} (o : M.Orbits m) : M.Orbits m := ⟨o.1, -o.2⟩

theorem opposite_sq {m : ℕ} (o : M.Orbits m) : M.opposite (M.opposite o) = o := by
  rcases o with ⟨i,x⟩
  exact congrArg (fun z : (M.A i).ShellOrbit (δ.natAbs*m) => (⟨i,z⟩ : M.Orbits m)) (neg_neg x)

def read {m : ℕ} (d : Fundamental δ m) (o : M.Orbits m) : s.field × Level.Values n :=
  d.read (M.localAction o.1) o.2.out

theorem read_opposite {m : ℕ} (d : Fundamental δ m) (o : M.Orbits m) :
    M.read d (M.opposite o) = (-(M.read d o).1,1 - (M.read d o).2) :=
  d.read_neg_out (M.localAction o.1) o.2

abbrev sign (D : Prescription GQ H) (i : M.I) :=
  OrderTate.signInput (M.A i) δ D (M.tate i)

def shell (m : Shell D) :
    ShellData.TorsionShell s.small (U (Level.moduli n p)) (Level.width n) where
  S := M.I
  H i := (M.A i).Rˣ
  sizes i := (M.A i).sizes
  X := M.Vectors m.val
  c₀ := c δ m.val
  negative := (W.fund m).negative
  centralizer _ x := (W.fund m).centralizer x
  P := M.point
  β i := (M.localAction i).tag W b m
  invariant_β i := (M.localAction i).tag_invariant W b m
  coord := W.tuple b m.property.1
  J := ↥δ.natAbs.primeFactors
  r j := j.val
  T i x := ((M.sign D i).data (Int.squarefree_natAbs.mpr (W.pair m).fixed) W.fixed).torsion
    x.val (shell_useful (b:=δ.natAbs) (M.A i).hN m x)
  isom i g x j := OrderTate.unit_transport D (Int.squarefree_natAbs.mpr (W.pair m).fixed)
    W.fixed (M.tate i) x.val (shell_useful (b:=δ.natAbs) (M.A i).hN m x)
    ((M.A i).act g x).val
    (shell_useful (b:=δ.natAbs) (M.A i).hN m ((M.A i).act g x)) j g
    ((M.A i).smul_apply g x)

theorem read_orbit (m : Shell D) (o : M.Orbits m.val) :
    W.decode b m.property.1 ((M.shell W b m).data.tag o) = M.read (W.fund m) o :=
  (M.localAction o.1).read_tag W b m o.2.out

def charts (i : M.I) : GramData (M.A i).N (δ.natAbs * D.M) where
  basis := (M.norm i).basis
  two := dvd_mul_of_dvd_right ((by decide : 2 ∣ 8).trans W.eight) _
  rational := (M.norm i).rational
  split := by
    intro r hr hr'
    apply (M.norm i).split r hr
    intro hd
    apply hr'
    apply dvd_mul_of_dvd_right
    rcases hr.dvd_mul.mp hd with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact h.trans ((by decide : 2 ∣ 8).trans W.eight)
      · exact Nat.dvd_of_mem_primeFactors (W.level (Nat.mem_primeFactors.mpr ⟨hr,h,M.level_ne⟩))
    · exact h.trans W.reduction

def lattices (n₀ : Shell D) :
    Lattices D δ (Level.moduli n p) (fun m => (M.shell W b m).data) where
  I := M.I
  i₀ := M.i₀
  V i := (M.A i).V
  N i := (M.A i).N
  hN i := (M.A i).hN
  charts i := M.charts W i
  size i := Fintype.card (M.A i).Rˣ
  point := M.point
  pairs _ := Equiv.refl _
  size_eq _ _ := rfl
  point_eq _ _ := rfl
  vector _ _ := Equiv.refl _
  levels i := (W.factors b n₀.property.1 i).large
  periods i r hr hd := dvd_mul_of_dvd_right (Level.supported W.reduction W.level i r hr hd) _
  orientation i := (M.localAction i).coord W b
  labels m i x := ((M.localAction i).tag_spec W b m x).symm
  choices m := ⟨W.base b m.property.1,rfl⟩

end ReductionModel
#print axioms ReductionModel.shell
#print axioms ReductionModel.lattices
#print axioms ReductionModel.read_orbit
end PrimeTwists
