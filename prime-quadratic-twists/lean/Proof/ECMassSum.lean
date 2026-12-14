import ECMassBase

/-!
# Counting prime-to-p degree choices in complete blocks

An index records a degree strictly between pa and p(a+1), a subgroup
at this degree and a marking. Reversing both degree indices pairs d with
pm − d. This evaluates the sum without division in the natural numbers.
-/

namespace PrimeTwists.Elliptic.Mass

abbrev Selections (p m : ℕ) :=
  Σ (a : Fin m) (b : Fin (p - 1)), Fin (p * a.val + b.val + 1) × Fin 12

theorem selection_count (p m : ℕ) (hp : 3 < p) :
    p * Nat.card (Selections p m) = 6 * (p - 1) * (p * m)^2 := by
  let f (a : Fin m) (b : Fin (p - 1)) := (p * a.val + b.val + 1) * 12
  have card : Nat.card (Selections p m) = ∑ a, ∑ b, f a b := by
    simp only [Selections, Nat.card_sigma, Nat.card_prod, Nat.card_fin, f]
  have reverse : (∑ a : Fin m, ∑ b : Fin (p - 1), f a.rev b.rev) = ∑ a, ∑ b, f a b := by
    calc
      _ = ∑ a : Fin m, ∑ b, f a.rev b :=
        Finset.sum_congr rfl fun a _ => Equiv.sum_comp Fin.revPerm (f a.rev)
      _ = _ := Equiv.sum_comp Fin.revPerm (fun a => ∑ b, f a b)
  have pair (a : Fin m) (b : Fin (p - 1)) : f a b + f a.rev b.rev = p * m * 12 := by
    have ha : a.val + a.rev.val + 1 = m := by rw [Fin.val_rev]; omega
    have hb : b.val + b.rev.val + 2 = p := by rw [Fin.val_rev]; omega
    have he : p * a.val + b.val + 1 + (p * a.rev.val + b.rev.val + 1) = p * m := by
      calc
        _ = p * (a.val + a.rev.val) + (b.val + b.rev.val + 2) := by ring
        _ = p * (a.val + a.rev.val + 1) := by rw [hb]; ring
        _ = _ := by rw [ha]
    unfold f
    rw [← add_mul, he]
  have total : Nat.card (Selections p m) + Nat.card (Selections p m) =
      m * ((p - 1) * (p * m * 12)) := by
    rw [card]
    conv_lhs => rhs; rw [← reverse]
    simp only [← Finset.sum_add_distrib, pair, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  calc
    _ = p * (m * ((p - 1) * (p * m * 6))) := by
      congr 1
      rw [show m * ((p - 1) * (p * m * 12)) = m * ((p - 1) * (p * m * 6)) +
        m * ((p - 1) * (p * m * 6)) by ring] at total
      omega
    _ = _ := by ring

theorem selection_prime {p m : ℕ} [Fact p.Prime] (a : Fin m) (b : Fin (p - 1)) :
    0 < p*a.val+b.val+1 ∧ p.Coprime (p*a.val+b.val+1) ∧ p*a.val+b.val+1 ≤ p*m := by
  refine ⟨by omega, (Fact.out : p.Prime).coprime_iff_not_dvd.mpr ?_, ?_⟩
  · rw [add_assoc, Nat.dvd_add_right (Nat.dvd_mul_right p a.val)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · have h := Nat.mul_le_mul_left p a.isLt
    rw [Nat.mul_succ] at h
    omega

theorem selection_eq {p m : ℕ} {a a' : Fin m} {b b' : Fin (p - 1)}
    (h : p*a.val + b.val + 1 = p*a'.val + b'.val + 1) : a = a' ∧ b = b' := by
  have hb := congrArg (fun x => x % p) (Nat.succ.inj h)
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (show b.val < p by omega),
    Nat.mod_eq_of_lt (show b'.val < p by omega)] at hb
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (by omega)), Fin.ext hb⟩

#print axioms selection_count
#print axioms selection_prime
#print axioms selection_eq

end PrimeTwists.Elliptic.Mass
