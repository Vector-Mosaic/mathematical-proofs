import CovolumeLift
import CovolumeProduct

/-!
# Effective group counts

The projective quotient removes the three free units exactly, including
in residue characteristic two. Every lift over ℤ has eight central choices.
-/
noncomputable section
open Matrix TwoMarked.Orbit
open scoped MatrixGroups
namespace TwoMarked.Covolume

variable {R S : Type} [CommRing R] [CommRing S]

def center (u : Units3 R) : G' R where
  val i := (expand u i : R) • (1 : Orbit.Small R)
  property := by
    rw [factor_eq_prod]
    simp only [det_smul, det_one, mul_one, Finset.prod_pow, prod_expand, one_pow]

theorem center_injective : Function.Injective (center (R := R)) := by
  intro u v hu
  funext i
  have h := congrArg (fun g : G' R => g.val i.castSucc 0 0) hu
  apply Units.ext
  simpa [center,expand_castSucc] using h

@[simp] theorem project_center (u : Units3 R) : project (center u) = 1 :=
  (project_ker _).mpr ⟨_,prod_expand u,fun _ => rfl⟩

theorem center_ker {g : G' R} (hg : project g = 1) : ∃ u, center u = g := by
  obtain ⟨c,hc,he⟩ := (project_ker _).mp hg
  have hu : ∀ i, IsUnit (c i) :=
    IsUnit.prod_univ_iff.mp (hc.symm ▸ (isUnit_one : IsUnit (1:R)))
  let u : Units3 R := fun i => (hu i.castSucc).unit
  have e := determined (prod_expand u) hc (fun i => by rw [expand_castSucc]; rfl)
  refine ⟨u,G'.ext (funext fun i => ?_)⟩
  rw [he]
  change (expand u i : R) • _ = _
  exact congrArg (· • (1 : Orbit.Small R)) (congrFun e i)

def liftAt (g : G R) (u : Units3 R) : G' R := center u * G.repr g

@[simp] theorem project_liftAt (g : G R) (u : Units3 R) : project (liftAt g u) = g := by
  rw [liftAt, map_mul, project_center, one_mul, G.project_repr]

theorem liftAt_injective (g : G R) : Function.Injective (liftAt g) :=
  fun _ _ h => center_injective (mul_right_cancel h)

theorem liftAt_exists {g : G R} {a : G' R} (he : project a = g) :
    ∃ u, liftAt g u = a := by
  obtain ⟨u,hu⟩ := center_ker (g := a * (G.repr g)⁻¹) (by simp [he])
  exact ⟨u, by simp [liftAt, hu]⟩

def lifts (g : G R) : Units3 R ≃ {a : G' R // project a = g} :=
  Equiv.ofBijective (fun u => ⟨liftAt g u,project_liftAt _ _⟩)
    ⟨fun _ _ h => liftAt_injective g (congrArg Subtype.val h), by
      rintro ⟨a,ha⟩
      obtain ⟨u,hu⟩ := liftAt_exists ha
      exact ⟨u, Subtype.ext hu⟩⟩

theorem integer_lifts (g : G ℤ) : Nat.card {a : G' ℤ // project a = g} = 8 := by
  rw [← Nat.card_congr (lifts g), Nat.card_eq_fintype_card]
  decide

def quotientSplit (R : Type) [CommRing R] : Units3 R × G R ≃ G' R :=
  Equiv.ofBijective (fun a => liftAt a.2 a.1) <| by
    constructor
    · rintro ⟨u,g⟩ ⟨v,h⟩ he
      have hproj := congrArg project he
      change project (liftAt g u) = project (liftAt h v) at hproj
      rw [project_liftAt, project_liftAt] at hproj
      subst h
      exact Prod.ext (liftAt_injective g he) rfl
    · intro a
      obtain ⟨u,hu⟩ := liftAt_exists (a := a) rfl
      exact ⟨(u, project a),hu⟩

theorem finite_effective [Finite R] :
    Nat.card (G R) = Nat.card SL(2,R) ^ 4 := by
  have h := Nat.card_congr ((quotientSplit R).trans split.symm)
  rw [Nat.card_prod, Nat.card_prod] at h
  have h' := Nat.mul_left_cancel (Nat.card_pos (α := Units3 R)) h
  rwa [Nat.card_fun, Nat.card_fin] at h'

theorem finite_group_mass (p : ℕ) [Fact p.Prime] :
    (Nat.card (G (ZMod p)) : ℝ) / (p:ℝ)^12 / (padicNorm p 8 : ℝ) = groupLocal p := by
  rw [groupLocal, finite_effective, Nat.cast_pow, div_pow, ← pow_mul]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.finite_group_mass
#print axioms TwoMarked.Covolume.integer_lifts
