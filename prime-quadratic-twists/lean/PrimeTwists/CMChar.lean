module

public import PrimeTwists.GenusAction
public import PrimeTwists.CMPrincipal
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

/-!
# Character of a CM ideal class

For representatives prime to D the norm weight descends to the class
group. Only the implication that it equals 1 on a principal product of
nonzero weight is needed. Multiplying twice by the same representative
of the inverse class avoids any choice of a coprime principal generator.
-/

noncomputable section
namespace PrimeTwists.CM
open TauCeti
open scoped NumberField nonZeroDivisors

variable {D d : ℤ}

theorem symbol_unit {b : ℤ} (h : D.gcd b = 1) : IsUnit (kroneckerSym D b) := by
  apply Int.isUnit_iff.mpr
  exact (kroneckerSym_trichotomy D b).resolve_left (by
    exact fun hz => kroneckerSym_eq_zero_iff.mp hz h)

theorem symbol_sq {n a : ℤ} (hD : D ≡ 1 [ZMOD 4]) (hn : n ≠ 0)
    (hs : (4:ℤ) * n ≡ a ^ 2 [ZMOD D]) (h : kroneckerSym D n ≠ 0) :
    kroneckerSym D n = 1 := by
  have hc : D.gcd 2 = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2:ℤ).natAbs = 2 from rfl,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_two_right, Int.natAbs_odd, Int.odd_iff]
    have h4 := hD.eq
    omega
  have ht : kroneckerSym D 4 = 1 := by
    rw [show (4:ℤ) = 2 ^ 2 by norm_num, kroneckerSym_pow_right]
    rcases Int.isUnit_iff.mp (symbol_unit hc) with he | he <;> norm_num [he]
  have e := kroneckerSym_mod_right' (.inr hD) hs.eq
  rw [kroneckerSym_mul_right D (by decide : (4:ℤ) ≠ 0) hn, ht, one_mul,
    kroneckerSym_pow_right] at e
  have ha : kroneckerSym D a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at e
    exact h e
  rcases (kroneckerSym_trichotomy D a).resolve_left ha with ho | ho <;> norm_num [e, ho]

/-- Actual ideal representatives. Their degrees are absolute norms.
No formula for the character of a Frobenius translation is assumed. -/
structure Representatives (D d : ℤ) (J : Type) [CommGroup J] (degree : J → ℤ) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  dim : Module.finrank ℚ K = 2
  discr : NumberField.discr K = D * d
  imag : D * d < 0
  modD : D ≡ 1 [ZMOD 4]
  modd : d ≡ 1 [ZMOD 4]
  classes : J ≃* ClassGroup (𝓞 K)
  rep : J → (Ideal (𝓞 K))⁰
  mk_rep : ∀ i, ClassGroup.mk0 (rep i) = classes i
  norm : ∀ i, degree i = (Ideal.absNorm (rep i).val : ℤ)
  good : ∀ i, D.gcd (degree i) = 1
  goodd : ∀ i, d.gcd (degree i) = 1

attribute [instance] Representatives.field Representatives.nf

variable {J : Type} [CommGroup J] {degree : J → ℤ}

namespace Representatives
variable (R : Representatives D d J degree)

/-- The second description of the same factorization of the discriminant. -/
def swap : Representatives d D J degree where
  K := R.K
  dim := R.dim
  discr := by rw [mul_comm]; exact R.discr
  imag := by rw [mul_comm]; exact R.imag
  modD := R.modd
  modd := R.modD
  classes := R.classes
  rep := R.rep
  mk_rep := R.mk_rep
  norm := R.norm
  good := R.goodd
  goodd := R.good

def weight (I : (Ideal (𝓞 R.K))⁰) : ℤ :=
  kroneckerSym D ↑(Ideal.absNorm I.val)

theorem weight_mul (I L : (Ideal (𝓞 R.K))⁰) :
    R.weight (I * L) = R.weight I * R.weight L := by
  have hi := (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  have hl := (Ideal.absNorm_pos_of_nonZeroDivisors L).ne'
  unfold weight
  rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, kroneckerSym_mul_right D
    (by exact_mod_cast hi) (by exact_mod_cast hl)]

theorem weight_rep (i : J) : R.weight (R.rep i) = kroneckerSym D (degree i) := by
  rw [R.norm i]
  rfl

theorem wt_unit (i : J) : IsUnit (R.weight (R.rep i)) := by
  rw [R.weight_rep]
  exact symbol_unit (R.good i)

include R in
theorem degree_pos (i : J) : 0 < degree i := by
  rw [R.norm]
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (R.rep i)

theorem principal (I : (Ideal (𝓞 R.K))⁰) (hI : ClassGroup.mk0 I = 1)
    (hi : R.weight I ≠ 0) : R.weight I = 1 := by
  obtain ⟨a,ha⟩ := CMPrincipal.principal_norm R.K R.dim (R.discr.symm ▸ R.imag)
    D (by rw [R.discr]; exact dvd_mul_right _ _) I.val
      ((ClassGroup.mk0_eq_one_iff I.property).mp hI)
  exact symbol_sq R.modD (by exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors I).ne') ha hi

/-- Comparison of any two representatives of the same class, using
the fixed representative of the inverse class in both products. -/
theorem same (I : (Ideal (𝓞 R.K))⁰) (i : J) (hI : ClassGroup.mk0 I = R.classes i)
    (hi : R.weight I ≠ 0) : R.weight I = R.weight (R.rep i) := by
  have h := (R.wt_unit i⁻¹).ne_zero
  apply mul_right_cancel₀ h
  rw [← R.weight_mul, ← R.weight_mul]
  have H (L : (Ideal (𝓞 R.K))⁰) (he : ClassGroup.mk0 L = R.classes i)
      (hu : R.weight L ≠ 0) : R.weight (L * R.rep i⁻¹) = 1 :=
    R.principal _ (by rw [map_mul, he, R.mk_rep, map_inv, mul_inv_cancel])
      (by rw [R.weight_mul]; exact mul_ne_zero hu h)
  exact (H _ hI hi).trans (H _ (R.mk_rep i) (R.wt_unit i).ne_zero).symm

def character : J →* ℤˣ :=
  MonoidHom.mk' (fun i => (R.wt_unit i).unit) fun i j => by
    apply Units.ext
    change R.weight (R.rep (i*j)) = R.weight (R.rep i) * R.weight (R.rep j)
    rw [← R.weight_mul]
    exact (R.same (R.rep i * R.rep j) (i*j)
      (by rw [map_mul, R.mk_rep, R.mk_rep, map_mul])
      (by
        rw [R.weight_mul]
        exact mul_ne_zero (R.wt_unit i).ne_zero (R.wt_unit j).ne_zero)).symm

theorem character_apply (i : J) : (R.character i : ℤ) = kroneckerSym D (degree i) :=
  R.weight_rep i

#print axioms character_apply
#print axioms character

end Representatives
end PrimeTwists.CM
