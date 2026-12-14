module

public import PrimeTwists.LocalFrame
public import PrimeTwists.OrderLattice

@[expose] public section

/-!
# The lattice coordinate from ring actions

The level actions come from the endomorphisms of a cyclic group. The
last ring map acts on the tangent space. No additivity of an orientation
function or choice of signs for the vectors is assumed.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical
open OrientationCube CMWindow LatticeTheta

/-- Actions at the cyclic level and on the tangent line. -/
structure LocalActions (A : OrderLattice) (n : ℕ) (K : Type) [Field K] where
  tangent : A.R →+* K
  level : ∀ i, A.R →+* ZMod (Level.modulus n i)

variable {A : OrderLattice} {n p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
    [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {δ : ℤ} {ε : ℤˣ}
    {H : Type} [CommGroup H] {D : Prescription GQ H}

namespace LocalActions

variable (F : LocalActions A n K) (W : CMWindow n δ ε p D) (b : TangentBasis p K)

def raw : ∀ i, A.N →+ ZMod (Level.moduli n p i) :=
  Fin.cases (LieCoordinate.r (ℓ:=p) b.ρ b.nz A.ι F.tangent)
    fun j => LevelCoordinate.r (Level.prime n j) (Level.e n j) A.ι A.half (F.level j)

theorem valid {m : ℕ} (hm : D.allowed m) (x : A.N)
    (he : shellIndex x = δ.natAbs * m) (i : Fin (Level.width n)) :
    ∃ u : (ZMod (Level.moduli n p i))ˣ, (u : ZMod (Level.moduli n p i)) = F.raw b i x ∧ (W.factors b hm i).allowed u := by
  have hs := W.image_square hm A he
  cases i using Fin.cases with
  | zero =>
    obtain ⟨u,hu,hc,_⟩ := LieCoordinate.r_spec b.ρ b.nz A.ι F.tangent b.neg (W.nonsquare hm) hs
    exact ⟨u,hu.symm,hc⟩
  | succ j =>
    obtain ⟨y,hx⟩ := A.odd (x:=x) (he.symm ▸ W.odd hm)
    exact LevelCoordinate.r_mem (Level.prime n j) (Level.e n j) (c δ m)
      (W.congr hm) (W.split_one hm j) A.ι A.half (F.level j) hx hs

def coord : Coordinates D δ.natAbs (Level.moduli n p) A.N where
  r := F.raw b
  unit := by
    rintro x ⟨m,hm,he⟩ i
    obtain ⟨u,hu,_⟩ := F.valid W b hm x he i
    exact ⟨u,hu⟩

theorem coord_allowed {m : ℕ} (hm : D.allowed m) (x : A.N)
    (he : shellIndex x = δ.natAbs * m) (i : Fin (Level.width n)) :
    (W.factors b hm i).allowed ((F.coord W b).label x i) := by
  obtain ⟨u,hu,ha⟩ := F.valid W b hm x he i
  exact (show u = (F.coord W b).label x i from Units.ext
    (hu.trans ((F.coord W b).label_apply (x:=x) ⟨m,hm,he⟩ i).symm)) ▸ ha

theorem has_label {m : ℕ} (hm : D.allowed m) (x : A.N)
    (he : shellIndex x = δ.natAbs * m) :
    ∃! β, W.tuple b hm β = (F.coord W b).label x :=
  ((W.origins b hm).choose_spec _).mp (F.coord_allowed W b hm x he)

abbrev Vector (A : OrderLattice) (δ : ℤ) (m : Shell D) :=
  ↥(shellIndices A.hN (δ.natAbs*m.val))

variable (m : Shell D)
def tag (x : Vector A δ m) : Labels (Level.width n) :=
  (F.has_label W b m.property.1 x.val (A.shell_index x)).exists.choose

theorem tag_spec (x : Vector A δ m) :
    W.tuple b m.property.1 (F.tag W b m x) = (F.coord W b).label x.val :=
  (F.has_label W b m.property.1 x.val (A.shell_index x)).exists.choose_spec

theorem coord_eq (x : Vector A δ m) (i : Fin (Level.width n)) :
    (W.tuple b m.property.1 (F.tag W b m x) i : ZMod _) = F.raw b i x.val := by
  rw [F.tag_spec]
  exact (F.coord W b).label_apply ⟨m.val,m.property.1,A.shell_index x⟩ i

theorem tangent_tag (x : Vector A δ m) :
    (W.decode b m.property.1 (F.tag W b m x)).1 = F.tangent (A.ι x.val) := by
  let u : (ZMod p)ˣ := W.tuple b m.property.1 (F.tag W b m x) 0
  have hu : (u : ZMod p) = LieCoordinate.r b.ρ b.nz A.ι F.tangent x.val :=
    F.coord_eq W b m x 0
  change LieCoordinate.decode b.ρ u = _
  rw [LieCoordinate.decode, hu]
  exact LieCoordinate.r_decode b.ρ b.nz A.ι F.tangent b.neg
    (W.nonsquare m.property.1) (W.image_square m.property.1 A (A.shell_index x))

theorem level_tag (x : Vector A δ m) {y : A.R} (hx : A.ι x.val = 2*y - 1) (i : Level.Slot n) :
    (W.decode b m.property.1 (F.tag W b m x)).2 i = F.level i y :=
  LevelCoordinate.decode_r (Level.prime n i) (Level.e n i) A.ι A.half (F.level i) hx
    (F.coord_eq W b m x i.succ)

end LocalActions

#print axioms LocalActions.valid
#print axioms LocalActions.tag_spec
#print axioms LocalActions.tangent_tag
#print axioms LocalActions.level_tag
end PrimeTwists
