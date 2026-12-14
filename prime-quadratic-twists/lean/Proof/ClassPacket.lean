import ClassSum

/-!
# The CM parameter set before reduction

A cyclic quotient and an ideal class determine a pair. For one tuple
of local roots the fibre is exactly one copy of the class group.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField nonZeroDivisors
open CMWindow
variable {B : ShortCurve} {F : Domain} {D d : ℤ} {n m : ℕ}

abbrev Packet (n : ℕ) (F : Domain) :=
  (𝓞 F.K →ₐ[ℤ] ZMod n) × F.Pic

def level (u : Packet n F) : Level.Values n :=
  fun j => ((u.1 (F.order.symm QuadraticAlgebra.omega)).val : ZMod (Level.modulus n j))

theorem pair_disc (h : HeegnerPair n D d) (he : d.natAbs = m) :
    disc D m = D*d := by
  rw [disc, neg_mul, ← Int.natCast_mul, ← he, ← Int.natAbs_mul, Int.natCast_natAbs,
    abs_of_neg (lt_trans h.imag (by decide)), neg_neg]

/-- Each oriented cyclic quotient is uniquely recovered from the local
values of the action of the integral generator. -/
theorem quotient_eq (S : Sheet B D d) (u : Packet (conductor B) S.F)
    (h : level u = S.l) : u.1 = S.quotient := by
  have hh := level_map_unique (conductor_ne B) (c := S.F.c) (l := S.l)
    (f := u.1.comp S.F.order.symm.toAlgHom)
    (g := S.quotient.comp S.F.order.symm.toAlgHom)
    (fun j => congrFun h j) S.quotient_value
  apply AlgHom.ext
  intro a
  obtain ⟨z, rfl⟩ := S.F.order.symm.surjective a
  exact DFunLike.congr_fun hh z

def Sheet.classEquiv (S : Sheet B D d) :
    S.F.Pic ≃ {u : Packet (conductor B) S.F // level u = S.l} where
  toFun i := ⟨(S.quotient, i), funext S.quotient_value⟩
  invFun u := u.val.2
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (quotient_eq S u.val u.property).symm rfl)

/-- The finite exceptional set for transport of a specified list of
classes absorbs the norms of all its chosen integral representatives. -/
def Reps.exclude (R : Reps B F) : ℕ := ∏ i, R.norm i

theorem Reps.exclude_ne (R : Reps B F) : R.exclude ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Ideal.absNorm_ne_zero_of_nonZeroDivisors (R.I i)

theorem Reps.avoids (R : Reps B F) (p : ℕ) (hp : p.Coprime R.exclude) (i : F.Pic) :
    (R.norm i).Coprime p :=
  hp.symm.of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

#print axioms Sheet.classEquiv
#print axioms Reps.avoids
end PrimeTwists.Canonical
