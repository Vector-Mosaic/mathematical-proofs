module

public import PrimeTwists.CMNormSymm
public import PrimeTwists.CMChar

@[expose] public section

/-!
# The character sum over all integral ideals

Both discriminant factors give the same norm sign on ideals. At any
prime ideal, at least one factor is coprime to its norm. Agreement on
all integral ideals follows by ideal factorization. This includes ideals
over primes ramified in the quadratic field.
-/

noncomputable section
namespace PrimeTwists.CM.Representatives
open TauCeti Rankin
open scoped NumberField nonZeroDivisors
variable {D d : ℤ} {J : Type} [CommGroup J] {degree : J → ℤ}
  (R : Representatives D d J degree)

def onIdeal : (Ideal (𝓞 R.K))⁰ →* ℤˣ :=
  R.character.comp (R.classes.symm.toMonoidHom.comp ClassGroup.mk0)

theorem onIdeal_mk (I : (Ideal (𝓞 R.K))⁰) :
    R.onIdeal I = R.character (R.classes.symm (ClassGroup.mk0 I)) := rfl

theorem onIdeal_good (I : (Ideal (𝓞 R.K))⁰) (hc : (Ideal.absNorm I.val).Coprime D.natAbs) :
    (R.onIdeal I : ℤ) = normSign D d (Ideal.absNorm I.val) := by
  have h : D.gcd (Ideal.absNorm I.val : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact hc.symm
  rw [normSign_of_coprime D d (Ideal.absNorm_ne_zero_of_nonZeroDivisors I) hc]
  exact (R.same I (R.classes.symm (ClassGroup.mk0 I))
    (R.classes.apply_symm_apply _).symm (symbol_unit h).ne_zero).symm

theorem rep_good (i : J) : (Ideal.absNorm (R.rep i).val).Coprime D.natAbs := by
  have he := R.good i
  rw [R.norm, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at he
  exact Nat.coprime_comm.mp he

theorem onIdeal_rep (i : J) : R.onIdeal (R.rep i) = R.character i := by
  rw [R.onIdeal_mk, R.mk_rep, R.classes.symm_apply_apply]

theorem character_swap (i : J) : R.character i = R.swap.character i := by
  apply Units.ext
  rw [← R.onIdeal_rep i, ← R.swap.onIdeal_rep i, R.onIdeal_good _ (R.rep_good i),
    R.swap.onIdeal_good _ (R.swap.rep_good i)]
  exact normSign_swap R.K R.dim D d R.discr (R.rep i)

theorem onIdeal_swap (I : (Ideal (𝓞 R.K))⁰) : R.onIdeal I = R.swap.onIdeal I :=
  R.character_swap _

theorem onIdeal_prime (hc : D.natAbs.Coprime d.natAbs)
    (I : (Ideal (𝓞 R.K))⁰) (hp : Prime I.val) :
    (R.onIdeal I : ℤ) = normSign D d (Ideal.absNorm I.val) := by
  let : I.val.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨p,k,_,_,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow I.val
  by_cases h : p ∣ D.natAbs
  · have hd := Nat.Coprime.coprime_dvd_left h hc
    rw [R.onIdeal_swap, normSign_swap R.K R.dim D d R.discr]
    exact R.swap.onIdeal_good I (he.symm ▸ hd.pow_left k)
  · exact R.onIdeal_good I (he.symm ▸ (hp.coprime_iff_not_dvd.mpr h).pow_left k)

theorem onIdeal_all (hc : D.natAbs.Coprime d.natAbs)
    (I : (Ideal (𝓞 R.K))⁰) :
    (R.onIdeal I : ℤ) = normSign D d (Ideal.absNorm I.val) := by
  obtain ⟨I, hI⟩ := I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nonZeroDivisors.ne_zero hI rfl).elim
  | h₂ I hu =>
    have he : I = 1 := (Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm
    subst I
    change (R.onIdeal 1 : ℤ) = normSign D d (Ideal.absNorm 1)
    simp [normSign_one]
  | h₃ I P hi hp ih =>
    let i : (Ideal (𝓞 R.K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩
    let a : (Ideal (𝓞 R.K))⁰ := ⟨P,mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero⟩
    change (R.onIdeal (a * i) : ℤ) = normSign D d (Ideal.absNorm (a.val * i.val))
    rw [map_mul, Units.val_mul, map_mul, normSign_mul D d
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors a) (Ideal.absNorm_ne_zero_of_nonZeroDivisors i),
      R.onIdeal_prime hc a hp]
    exact congrArg (fun x => normSign D d (Ideal.absNorm a.val) * x) (ih i.property)

/-- The coefficient at n is a genuine sum of the class character over
the integral ideals of absolute norm n. -/
def idealSum (n : ℕ) : ℤ := ∑ I ∈ normFiber R.K n, (R.onIdeal I : ℤ)

theorem idealSum_eq (hc : D.natAbs.Coprime d.natAbs) (n : ℕ) (hn : n ≠ 0) :
    R.idealSum n = genusNumber R.K D d n := by
  unfold idealSum
  have h : ∀ I ∈ normFiber R.K n, (R.onIdeal I : ℤ) = normSign D d n := by
    intro I hI
    rw [R.onIdeal_all hc, (mem_normFiber R.K).mp hI]
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_normFiber_eq_dedekindZetaCoeff R.K hn,
    nsmul_eq_mul, genusNumber, mul_comm]

#print axioms onIdeal_all
#print axioms idealSum_eq
end PrimeTwists.CM.Representatives
