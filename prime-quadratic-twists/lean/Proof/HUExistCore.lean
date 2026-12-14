import Mathlib
import HUBase

/-!
# The field of germs of algebraic numbers

Lift a monic polynomial coefficientwise to a sequence of polynomials.
Its leading coefficient is still one at almost every index in the ultrafilter,
even if the lifts happen to have larger degree. Choosing roots at those indices
provides a root in the field of germs.
-/

noncomputable section
namespace PrimeTwists.Hecke.Ultra

open Filter Polynomial
open scoped Classical

abbrev K := Germ Ω Tate.K

def quotient : (ℕ → Tate.K) →+* K := Germ.coeRingHom Ω

theorem quotient_onto : Function.Surjective quotient :=
  fun x => Germ.inductionOn x fun a => ⟨a, rfl⟩

theorem quotient_eq (a b : ℕ → Tate.K) :
    quotient a = quotient b ↔ ∀ᶠ i in Ω, a i = b i :=
  Germ.coe_eq

theorem quotient_zero (a : ℕ → Tate.K) :
    quotient a = 0 ↔ ∀ᶠ i in Ω, a i = 0 := by
  rw [← map_zero quotient, quotient_eq]
  rfl

theorem char_zero : CharZero K := by
  let f := quotient.comp (Pi.constRingHom ℕ Tate.K)
  let : Algebra Tate.K K := f.toAlgebra
  exact charZero_of_injective_algebraMap (algebraMap Tate.K K).injective

attribute [local instance] char_zero

theorem closed : IsAlgClosed K := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hpos : 0 < p.natDegree := by
    by_contra! h
    have hd := Nat.eq_zero_of_le_zero h
    have he := hp.coeff_natDegree
    rw [hd] at he
    exact hirr.not_isUnit (by rw [eq_C_of_natDegree_eq_zero hd, he, map_one]; exact isUnit_one)
  obtain ⟨q, hq⟩ := Polynomial.map_surjective quotient quotient_onto p
  have he : ∀ᶠ i in Ω, (q.coeff p.natDegree) i = 1 := by
    have ht : quotient (q.coeff p.natDegree) = quotient 1 := by
      rw [← Polynomial.coeff_map, hq, hp.coeff_natDegree, map_one]
    exact (quotient_eq _ _).mp ht
  let v (i : ℕ) := Pi.evalRingHom (fun _ : ℕ => Tate.K) i
  let x (i : ℕ) := if hi : (q.map (v i)).degree ≠ 0 then
      (IsAlgClosed.exists_root (q.map (v i)) hi).choose else 0
  refine ⟨quotient x, ?_⟩
  rw [← hq, eval_map, eval₂_at_apply, quotient_zero]
  filter_upwards [he] with i hi
  have hn : (q.map (v i)).coeff p.natDegree ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact hi.trans_ne one_ne_zero
  have hne : (q.map (v i)).degree ≠ 0 := by
    simpa using degree_ne_of_natDegree_ne (hpos.trans_le (le_natDegree_of_ne_zero hn)).ne'
  have hh : (q.map (v i)).IsRoot (x i) := by
    unfold x
    rw [dite_eq_left hne]
    exact (IsAlgClosed.exists_root _ hne).choose_spec
  rw [IsRoot.def, eval_map, show x i = v i x from rfl, eval₂_at_apply] at hh
  exact hh

private def quotientAlg : (ℕ → Tate.K) →ₐ[ℚ] K :=
  { quotient with
    commutes' := fun r => DFunLike.congr_fun
      (Subsingleton.elim (quotient.comp (algebraMap ℚ (ℕ → Tate.K))) (algebraMap ℚ K)) r }

/-- A polynomial over the rationals can vanish only at finitely many values
of an injective sequence, so the germ of that sequence is transcendental. -/
theorem transcendental (x : ℕ → Tate.K) (hx : Function.Injective x) :
    Transcendental ℚ (quotient x) := by
  rintro ⟨p,hp,hx'⟩
  change aeval (quotientAlg x) p = 0 at hx'
  rw [aeval_algHom_apply] at hx'
  have he := (quotient_zero _).mp hx'
  let S := (p.aroots Tate.K).toFinset
  have hf : (x ⁻¹' (S : Set Tate.K)).Finite := S.finite_toSet.preimage hx.injOn
  have hn : ∀ᶠ i in Ω, x i ∉ S :=
    (show ∀ᶠ i in cofinite, x i ∉ S from hf.compl_mem_cofinite).filter_mono hyperfilter_le_cofinite
  obtain ⟨i,hi,hni⟩ := (he.and hn).exists
  apply hni
  apply Multiset.mem_toFinset.mpr
  refine Polynomial.mem_aroots.mpr ⟨hp, ?_⟩
  exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℕ => Tate.K) i) x p).trans hi

#print axioms closed
#print axioms transcendental
end PrimeTwists.Hecke.Ultra
