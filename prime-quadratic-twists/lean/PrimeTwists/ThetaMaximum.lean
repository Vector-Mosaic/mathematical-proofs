module

public import PrimeTwists.Class
public import PrimeTwists.ComplexAdic

@[expose] public section

/-!
# Exact transfer of a two-adic norm bound through unary theta multiplication

At each allowed index the paired nonzero shifts involve only smaller
allowed indices. The factor two strictly contracts every positive bound.
-/

namespace PrimeTwists

open ComplexAdic

/-- A uniform norm bound for the theta product bounds the original
coefficients, with equality wherever the product attains that bound. -/
theorem theta_maximum {H : Type*} [CommGroup H] {D : Prescription GQ H} {M : ℕ}
    (hM : 0 < M) (hd : D.M ∣ M) (F : ℕ → B) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ n, D.allowed n → ‖thetaMix M F n‖ ≤ r) :
    (∀ n, D.allowed n → ‖F n‖ ≤ r) ∧
    (∀ n, D.allowed n → ‖thetaMix M F n‖ = r → ‖F n‖ = r) := by
  have aux (n : ℕ) : D.allowed n →
      ‖F n‖ ≤ r ∧ (‖thetaMix M F n‖ = r → ‖F n‖ = r) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let J := (Finset.Icc 1 n).filter (fun j => M * j ^ 2 < n)
      let tail := ∑ j ∈ J, (2 : ℕ) • F (n - M * j ^ 2)
      have he : thetaMix M F n = F n + tail := thetaMix_eq M F n hM (D.pos n hn)
      have ht : ‖tail‖ ≤ ‖(2 : B)‖ * r := by
        apply Finset.sum_induction _ (fun x : B => ‖x‖ ≤ ‖(2 : B)‖ * r)
        · exact fun x y hx hy => (PadicComplex.isNonarchimedean 2 x y).trans (max_le hx hy)
        · rw [norm_zero]
          exact mul_nonneg norm_two_pos.le hr
        · intro j hj
          obtain ⟨hj', hlt⟩ := Finset.mem_filter.mp hj
          have hjpos : 0 < j := (Finset.mem_Icc.mp hj').1
          have ha : D.allowed (n - M * j ^ 2) :=
            D.residue n _ hn (Nat.sub_pos_of_lt hlt)
              (Nat.ModEq.of_dvd hd (theta_shift_mod hlt.le))
          have hs := Nat.sub_lt (D.pos n hn) (Nat.mul_pos hM (pow_pos hjpos 2))
          rw [two_nsmul, ← two_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (ih _ hs ha).1 norm_two_pos.le
      have hf : ‖F n‖ ≤ r := by
        have hneg : ‖-tail‖ ≤ r := by
          rw [norm_neg]
          exact ht.trans (mul_le_of_le_one_left hr norm_two_lt_one.le)
        have hu := (PadicComplex.isNonarchimedean 2 (thetaMix M F n) (-tail)).trans
          (max_le (h n hn) hneg)
        rwa [he, add_neg_cancel_right] at hu
      refine ⟨hf, fun hmax => le_antisymm hf ?_⟩
      by_contra! hlt
      have hpos : 0 < r := (norm_nonneg _).trans_lt hlt
      have hsmall : ‖tail‖ < r := ht.trans_lt (mul_lt_of_lt_one_left hpos norm_two_lt_one)
      have hu := (PadicComplex.isNonarchimedean 2 (F n) tail).trans_lt (max_lt hlt hsmall)
      exact (ne_of_lt hu) (he ▸ hmax)
  exact ⟨fun n hn => (aux n hn).1, fun n hn => (aux n hn).2⟩

#print axioms theta_maximum

end PrimeTwists
