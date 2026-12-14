module

public import PrimeTwists.ShellSeries
public import PrimeTwists.ShellSupport
public import PrimeTwists.OrientationCube
public import PrimeTwists.GenusCharacter

@[expose] public section

/-!
# Linear local coordinates on the ternary lattice

The orientation coordinates before restriction are additive maps into
residue rings. Requiring units only on the retained vectors suffices.
The common period also clears the norm test and all orientation moduli.
-/

noncomputable section
namespace PrimeTwists
open ComplexAdic OrientationCube LatticeTheta ZLattice
open scoped Pointwise
variable {H : Type} [CommGroup H] {k l : ℕ}

structure Coordinates (D : Prescription GQ H) (b : ℕ) (m : Fin k → ℕ)
    {V : Type} [NormedAddCommGroup V] (N : Submodule ℤ V) where
  r : ∀ i, N →+ ZMod (m i)
  unit : ∀ x, useful D b x → ∀ i, IsUnit (r i x)

namespace Coordinates
variable {D : Prescription GQ H} {b : ℕ} {m : Fin k → ℕ}
    {V : Type} [NormedAddCommGroup V] {N : Submodule ℤ V} (C : Coordinates D b m N)

open scoped Classical in
def label (x : N) : U m := fun i =>
  if h : IsUnit (C.r i x) then h.unit else 1

theorem label_apply {x : N} (hx : useful D b x) (i : Fin k) :
    (C.label x i : ZMod (m i)) = C.r i x := by
  simp [label, C.unit x hx i]

variable [InnerProductSpace ℝ V]

theorem periodic (hl : ∀ i, m i ∣ l) (x y : N)
    (hx : useful D b x) (hy : useful D b y) (hxy : (x:V)-y ∈ (l:ℝ) • N) :
    C.label x = C.label y := by
  obtain ⟨z, hz, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxy
  have hxz : x - y = l • (⟨z,hz⟩ : N) := by
    apply Subtype.ext
    change (x:V) - y = l • z
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact he.symm
  funext i
  apply Units.ext
  rw [C.label_apply hx, C.label_apply hy, ← sub_eq_zero, ← map_sub, hxz, map_nsmul,
    nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (hl i), zero_mul]

theorem scale (hN : IsEven N) (hb : 0 < b) (hl : ∀ i, m i ∣ l)
    (d : ℤ) (hd : IsCoprime d (↑(b*D.M):ℤ)) (hu : IsCoprime d (l:ℤ))
    (x : N) (hx : useful D b x) :
    C.label (d • x) = diagonal m hl (ZMod.unitOfIsCoprime d hu) * C.label x := by
  funext i
  apply Units.ext
  rw [C.label_apply ((useful_smul_iff hN hb hd x).mpr hx), diagonal_mul, C.label_apply hx,
    map_zsmul, zsmul_eq_mul]

def dirichlet (hl : ∀ i, m i ∣ l) (ψ : U m →* Rˣ) : DirichletCharacter ℂ l :=
  MulChar.equivToUnitHom.symm ((complexCharacter ψ).comp (diagonal m hl))

theorem dirichlet_apply (hl : ∀ i, m i ∣ l) (ψ : U m →* Rˣ) (d : ℤ)
    (hu : IsCoprime d (l:ℤ)) :
    dirichlet hl ψ d = fromIntegral (ψ (diagonal m hl (ZMod.unitOfIsCoprime d hu)) : R) := by
  unfold dirichlet
  rw [← ZMod.coe_unitOfIsCoprime d hu, MulChar.equivToUnitHom_symm_coe]
  rfl

theorem scalar (hN : IsEven N) (hb : 0 < b) (hl : ∀ i, m i ∣ l)
    (ψ : U m →* Rˣ) (d : ℤ) (hd : IsCoprime d (↑(b*D.M):ℤ)) (hu : IsCoprime d (l:ℤ))
    (x : N) (hx : useful D b x) :
    fromIntegral (ψ (C.label (d • x)) : R) =
      dirichlet hl ψ d * fromIntegral (ψ (C.label x) : R) := by
  rw [C.scale hN hb hl d hd hu x hx, map_mul, Units.val_mul, map_mul,
    dirichlet_apply hl ψ d hu]
end Coordinates

#print axioms Coordinates.periodic
#print axioms Coordinates.scale
#print axioms Coordinates.scalar
end PrimeTwists
