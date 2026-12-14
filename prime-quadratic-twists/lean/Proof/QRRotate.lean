import KDPrime
import PrimeTwists.Isogeny32

/-!
# Rotating a two-primary torsion point before projecting to either sign

The kernel of either projection on 64-torsion has at most 128 points.
If every conjugate of a point of order 64 lay there, the subgroup generated
by the point would have index at most two in the kernel. Doubling would
then give a Galois-stable cyclic subgroup of order 32, which is impossible.
Applying this at the last six levels gives one loss bound for all curves,
all orders and both signs.
-/

noncomputable section

namespace PrimeTwists.Descent

open Matrix Kummer
open scoped Classical WeierstrassCurve

private def projectSign (E : ShortCurve) (ε : ℤˣ) :
    Tate.Points E.model →+ Tate.Points E.model :=
  AddMonoidHom.id _ + (ε : ℤ) • (Tate.act E.model cc).toAddMonoidHom

private def lost (E : ShortCurve) (ε : ℤˣ) : AddSubgroup (Tate.Points E.model) where
  carrier := {X | (2^6 : ℕ) • X = 0 ∧ projectSign E ε X = 0}
  zero_mem' := ⟨smul_zero _, map_zero _⟩
  add_mem' := fun {X Y} hx hy ↦
    ⟨by rw [nsmul_add, hx.1, hy.1, zero_add], by rw [map_add, hx.2, hy.2, zero_add]⟩
  neg_mem' := fun {X} hx ↦
    ⟨by rw [← zero_sub, nsmul_sub, nsmul_zero, hx.1, sub_zero], by rw [map_neg, hx.2, neg_zero]⟩

private theorem lost_bound (E : ShortCurve) (ε : ℤˣ) :
    Finite (lost E ε) ∧ Nat.card (lost E ε) ≤ 128 := by
  let A := Tate.ρ E.model cc
  have hA : A * A = 1 := by
    unfold A
    rw [← map_mul, show cc * cc = 1 from Tate.conjugation_squared Tate.embedding, map_one]
  have hd : A.det = -1 := Tate.determinant E.model 0 Tate.embedding
  let C := if ε = 1 then -A else A
  have hs : C * C = 1 := by
    unfold C
    split
    · rw [neg_mul_neg, hA]
    · exact hA
  have hdet : C.det = -1 := by
    unfold C
    split
    · rw [det_neg, Fintype.card_fin, hd]
      norm_num
    · exact hd
  choose v hv using fun X : lost E ε ↦ (Tate.tors_kernel E.model 6 X.val).mp X.property.1
  have hf (X : lost E ε) : redMat 6 C *ᵥ v X = v X := by
    apply Tate.tors_faithful E.model 6
    have hx : X.val + (ε : ℤ) • Tate.act E.model cc X.val = 0 := X.property.2
    rcases Int.units_eq_one_or ε with h | h
    · rw [show C = -A from ite_eq_left h, map_neg, neg_mulVec, map_neg, ← Tate.tors_equivariant, hv]
      rw [congrArg Units.val h, Units.val_one, one_smul] at hx
      exact (eq_neg_of_add_eq_zero_left hx).symm
    · rw [show C = A from ite_eq_right (by rw [h]; decide), ← Tate.tors_equivariant, hv]
      rw [congrArg Units.val h, Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hx
      exact hx.symm
  let f : lost E ε → {x : V 6 // redMat 6 C *ᵥ x = x} := fun X ↦ ⟨v X, hf X⟩
  have hi : Function.Injective f := by
    intro X Y he
    apply Subtype.ext
    rw [← hv X, ← hv Y, show v X = v Y from congrArg Subtype.val he]
  exact ⟨Finite.of_injective f hi, (Nat.card_le_card_of_injective f hi).trans
    (card_fixed_vectors C hs hdet 6)⟩

/-- In a group of exponent dividing 64, an element of order 64 whose cyclic
subgroup has index at most two generates all doubles after doubling. -/
private theorem double_span {G : Type*} [AddCommGroup G] [Finite G] (hc : Nat.card G ≤ 128)
    (X Y : G) (hx : addOrderOf X = 64) (hy : (64 : ℕ) • Y = 0) :
    ∃ k : ℤ, (2 : ℕ) • Y = k • ((2 : ℕ) • X) := by
  let H := AddSubgroup.zmultiples X
  have h0 := Nat.card_pos (α := G)
  have h1 : 64 * H.index = Nat.card G := by
    rw [← H.card_mul_index, show Nat.card H = 64 from (Nat.card_zmultiples X).trans hx]
  have hm : (2 : ℕ) • Y ∈ H := by
    have h := H.nsmul_index_mem Y
    rcases show H.index = 1 ∨ H.index = 2 by omega with hi | hi
    · rw [hi, one_smul] at h
      exact H.nsmul_mem h 2
    · rwa [hi] at h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have hd : (addOrderOf X : ℤ) ∣ 32 * k := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, mul_smul, hk]
    change ((32 : ℕ) : ℤ) • ((2 : ℕ) • Y) = 0
    rw [natCast_zsmul, ← mul_smul]
    exact hy
  rw [hx] at hd
  obtain ⟨a, ha⟩ : (2 : ℤ) ∣ k := by omega
  exact ⟨a, by rw [← hk, ha, mul_comm, mul_smul, two_zsmul, two_nsmul]⟩

private theorem rotate_64 (E : ShortCurve) (P : Tate.Points E.model) (hp : addOrderOf P = 64)
    (ε : ℤˣ) : ∃ g : GQ, projectSign E ε (Tate.act E.model g P) ≠ 0 := by
  by_contra! h
  have ht : (2^6 : ℕ) • P = 0 := by
    rw [show (2^6 : ℕ) = 64 by decide, ← hp, addOrderOf_nsmul_eq_zero]
  obtain ⟨hf, hc⟩ := lost_bound E ε
  have hm (g : GQ) : Tate.act E.model g P ∈ lost E ε :=
    ⟨by rw [← map_nsmul, ht, map_zero], h g⟩
  have hP : P ∈ lost E ε := by
    have h1 : Tate.act E.model 1 P = P := WeierstrassCurve.Affine.Point.map_id P
    exact h1 ▸ hm 1
  let X : lost E ε := ⟨P, hP⟩
  have hx : addOrderOf X = 64 :=
    (addOrderOf_injective (lost E ε).subtype Subtype.val_injective X).symm.trans hp
  apply Isogeny32.no_stable E ((2 : ℕ) • P)
  · rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [hp]; decide), hp]
  intro g
  let Y : lost E ε := ⟨Tate.act E.model g P, hm g⟩
  have hy : (64 : ℕ) • Y = 0 := Subtype.ext Y.property.1
  obtain ⟨k, hk⟩ := double_span hc X Y hx hy
  refine ⟨k, ?_⟩
  rw [map_nsmul]
  exact congrArg (lost E ε).subtype hk

/-- Rotating the point before projecting to either sign costs at most
five powers of two in the order of the point. -/
theorem rotate_bound (E : ShortCurve) (j : ℕ) (V : Tate.Points E.model)
    (hV : (2^j : ℕ) • V = 0) (ε : ℤˣ) : ∃ g : GQ,
    addOrderOf V ∣ 32 * addOrderOf (Tate.act E.model g V +
      (ε : ℤ) • Tate.act E.model cc (Tate.act E.model g V)) := by
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hV)
  by_cases h : r ≤ 5
  · exact ⟨1, dvd_mul_of_dvd_left (hr ▸ pow_dvd_pow (2 : ℕ) h) _⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 6 ≤ r by omega)
  have hm : addOrderOf ((2 ^ s : ℕ) • V) = 64 := by
    rw [addOrderOf_nsmul_of_dvd (by positivity) (by rw [hr]; exact pow_dvd_pow _ (by omega)),
      hr, hs, pow_add, Nat.mul_div_cancel _ (by positivity)]
    decide
  obtain ⟨g, hg⟩ := rotate_64 E _ hm ε
  rw [map_nsmul, map_nsmul] at hg
  let Q := projectSign E ε (Tate.act E.model g V)
  have hQ : (2 ^ j : ℕ) • Q = 0 := by
    unfold Q
    rw [← map_nsmul, ← map_nsmul, hV, map_zero, map_zero]
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ)
  have hsb : s < b := by
    by_contra! hbs
    apply hg
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    exact hb ▸ pow_dvd_pow (2 : ℕ) hbs
  refine ⟨g, ?_⟩
  change addOrderOf V ∣ 2 ^ 5 * addOrderOf Q
  rw [hr, hb, ← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem rotate (E : ShortCurve) : ∃ C : ℕ, C ≠ 0 ∧ ∀ j : ℕ, ∀ V : Tate.Points E.model,
    (2^j : ℕ) • V = 0 → ∀ ε : ℤˣ, ∃ g : GQ,
      addOrderOf V ∣ C * addOrderOf (Tate.act E.model g V +
        (ε : ℤ) • Tate.act E.model cc (Tate.act E.model g V)) :=
  ⟨32, by decide, rotate_bound E⟩

#print axioms rotate_bound
#print axioms rotate

end PrimeTwists.Descent
