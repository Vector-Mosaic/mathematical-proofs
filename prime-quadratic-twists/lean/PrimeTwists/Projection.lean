module

public import Mathlib

@[expose] public section

/-!
# A cyclic coordinate detecting the two-primary order

Section 5 of the prime-twist argument. A point of even order is detected by
a cyclic coordinate on which its half-order multiple is nonzero. The lost
factor in its order is then odd, so this one coordinate retains the entire
two-primary part. The same projection annihilates orders with bounded
two-primary part after multiplication by the bound.
-/

namespace PrimeTwists

private theorem order_dvd_modulus {n : ℕ} (z : ZMod n) : addOrderOf z ∣ n :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ZModModule.char_nsmul_eq_zero n z)

/-- The source can be infinite. Excluding the next power of two also excludes
infinite order, for which `addOrderOf` is zero. -/
theorem torsion_projection {A : Type*} [AddCommGroup A] {a τ : ℕ}
    (φ : A →+ ZMod (2 ^ a)) (y : A) (hy : ¬ 2 ^ (τ + 1) ∣ addOrderOf y) :
    (2 ^ τ : ℕ) • φ y = 0 := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (order_dvd_modulus (φ y))
  have hle : k ≤ τ := by
    by_contra! h
    apply hy
    apply dvd_trans _ (addOrderOf_map_dvd φ y)
    rw [hk]
    exact pow_dvd_pow 2 h
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  rw [hk]
  exact pow_dvd_pow 2 hle

/-- A coordinate detecting the half-order multiple loses only an odd factor. -/
private theorem keeps_two_part {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (x : A) (b : ℕ) (hx : 2 ^ b ∣ addOrderOf x)
    (h : φ ((addOrderOf x / 2) • x) ≠ 0) :
    2 ^ b ∣ addOrderOf (φ x) := by
  obtain ⟨r, hr⟩ := addOrderOf_map_dvd φ x
  have hodd : ¬ 2 ∣ r := by
    intro he
    apply h
    rw [map_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hr, Nat.mul_div_assoc _ he]
    exact dvd_mul_right _ _
  rw [hr] at hx
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left b).dvd_of_dvd_mul_right hx

/-- A prime-power coordinate witnessing the required divisibility must be dyadic. -/
private theorem dyadic_coordinate {A : Type*} [AddCommGroup A] (x : A)
    {p a b : ℕ} (hp : p.Prime) (φ : A →+ ZMod (p ^ a))
    (hb : 0 < b) (hx : 2 ^ b ∣ addOrderOf (φ x)) :
    b ≤ a ∧ ∃ ψ : A →+ ZMod (2 ^ a), 2 ^ b ∣ addOrderOf (ψ x) := by
  have h := hx.trans (order_dvd_modulus (φ x))
  have htwo : 2 = p :=
    Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp ((dvd_pow_self 2 hb.ne').trans h)
  subst p
  exact ⟨(Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp h, φ, hx⟩

/-- A finite abelian group has a cyclic 2-power quotient detecting a given
positive power of two in an element's order. -/
theorem cyclic_projection {A : Type*} [AddCommGroup A] [Finite A]
    (x : A) (b : ℕ) (hb : 0 < b) (hx : 2 ^ b ∣ addOrderOf x) :
    ∃ a : ℕ, b ≤ a ∧ ∃ φ : A →+ ZMod (2 ^ a), 2 ^ b ∣ addOrderOf (φ x) := by
  have hsize := Nat.le_of_dvd (addOrderOf_pos x) ((dvd_pow_self 2 hb.ne').trans hx)
  have hhalf : (addOrderOf x / 2) • x ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < addOrderOf x / 2)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    omega
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  obtain ⟨i, hi⟩ : ∃ i, f ((addOrderOf x / 2) • x) i ≠ 0 := by
    by_contra! hall
    apply hhalf
    apply f.injective
    rw [map_zero]
    exact DirectSum.ext hall
  let φ := (DirectSum.component ℤ ι (fun j => ZMod (p j ^ e j)) i).toAddMonoidHom.comp
    f.toAddMonoidHom
  exact ⟨e i, dyadic_coordinate x (hp i) φ hb (keeps_two_part φ x b hx hi)⟩

/-- If the order of `x` has two-primary part exactly `2 ^ b`, the projected
point has precisely that order. -/
theorem cyclic_projection_exact {A : Type*} [AddCommGroup A] [Finite A]
    (x : A) (b : ℕ) (hb : 0 < b) (hx : 2 ^ b ∣ addOrderOf x)
    (hx' : ¬ 2 ^ (b + 1) ∣ addOrderOf x) :
    ∃ a : ℕ, b ≤ a ∧ ∃ φ : A →+ ZMod (2 ^ a), addOrderOf (φ x) = 2 ^ b := by
  obtain ⟨a, ha, φ, hφ⟩ := cyclic_projection x b hb hx
  exact ⟨a, ha, φ, Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (torsion_projection φ x hx')) hφ⟩

#print axioms torsion_projection
#print axioms cyclic_projection
#print axioms cyclic_projection_exact

end PrimeTwists
