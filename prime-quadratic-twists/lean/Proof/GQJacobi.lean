import Mathlib

/-!
# From a quadratic exponential sum to a Jacobi character

At an odd prime each value has one plus its quadratic character many
square roots. The constant term sums to zero against an injective
additive character. The Chinese remainder theorem preserves the resulting
identity, since each restriction of that additive character is injective.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical
open Finset

/-- The Jacobi symbol viewed as a complex function on the residue classes. -/
def jacobiValue (n : ℕ) (x : ZMod n) : ℂ :=
  (jacobiSym (x.val : ℤ) n : ℂ)

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem jacobiValue_intCast (k : ℤ) :
    jacobiValue n k = (jacobiSym k n : ℂ) := by
  apply congrArg (Int.cast : ℤ → ℂ)
  apply jacobiSym.mod_left'
  rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val]

theorem jacobiValue_natCast (k : ℕ) :
    jacobiValue n k = (jacobiSym (k : ℤ) n : ℂ) := by
  simpa only [Int.cast_natCast] using jacobiValue_intCast (n := n) (k : ℤ)

theorem jacobiValue_mul (x y : ZMod n) :
    jacobiValue n (x*y) = jacobiValue n x * jacobiValue n y := by
  conv_lhs => rw [← x.natCast_zmod_val, ← y.natCast_zmod_val, ← Nat.cast_mul]
  rw [jacobiValue_natCast, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  rfl

private theorem crt_jacobi (h : m.Coprime n) (x : ZMod m) (y : ZMod n) :
    jacobiValue (m*n) ((ZMod.chineseRemainder h).symm (x,y)) =
      jacobiValue m x * jacobiValue n y := by
  suffices ∀ z : ZMod (m*n), jacobiValue (m*n) z =
      jacobiValue m ((ZMod.chineseRemainder h) z).1 *
      jacobiValue n ((ZMod.chineseRemainder h) z).2 by
    simpa only [RingEquiv.apply_symm_apply] using this ((ZMod.chineseRemainder h).symm (x,y))
  intro z
  rw [← z.natCast_zmod_val, jacobiValue_natCast, map_natCast, Prod.fst_natCast,
    Prod.snd_natCast, jacobiValue_natCast, jacobiValue_natCast,
    jacobiSym.mul_right' _ (NeZero.ne m) (NeZero.ne n), Int.cast_mul]

theorem sum_product_equiv {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (e : U × V ≃ W) (f : W → ℂ) (g : U → ℂ) (h : V → ℂ)
    (he : ∀ x y, f (e (x,y)) = g x * h y) :
    ∑ z, f z = (∑ x, g x) * ∑ y, h y := by
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [he]

private def SumIdentity (n : ℕ) [NeZero n] : Prop :=
  ∀ ψ : AddChar (ZMod n) ℂ, Function.Injective ψ →
    ∑ x, ψ (x^2) = ∑ x, jacobiValue n x * ψ x

private theorem prime_identity {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    letI : Fact p.Prime := ⟨hp⟩
    SumIdentity p := by
  have : Fact p.Prime := ⟨hp⟩
  intro ψ hψ
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    exact fun h => (by decide : ¬ Odd 2) (h ▸ ho)
  have hz : ∑ x, ψ x = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one
    intro h
    exact one_ne_zero (hψ (show ψ 1 = ψ 0 by rw [h]; rfl))
  have count : ∑ t, ψ (t^2) = ∑ x, (quadraticChar (ZMod p) x + 1) • ψ x := by
    rw [← sum_fiberwise univ (fun t : ZMod p => t^2) (fun t => ψ (t^2))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const,
      ← natCast_zsmul, ← quadraticChar_card_sqrts hc x, Set.toFinset_ofPred]
  have j (x : ZMod p) : jacobiValue p x = (quadraticChar (ZMod p) x : ℂ) := by
    rw [jacobiValue, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [count, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul,
    sum_add_distrib, hz, add_zero, j]

private theorem mul_identity (h : m.Coprime n) (hm : SumIdentity m) (hn : SumIdentity n) :
    SumIdentity (m*n) := by
  intro ψ hψ
  let e := (ZMod.chineseRemainder h).symm
  let f := ψ.compAddMonoidHom (e.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  let g := ψ.compAddMonoidHom (e.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  have hf : Function.Injective f := fun x y hxy =>
    congrArg Prod.fst (e.injective (hψ (show ψ (e (x,0)) = ψ (e (y,0)) from hxy)))
  have hg : Function.Injective g := fun x y hxy =>
    congrArg Prod.snd (e.injective (hψ (show ψ (e (0,x)) = ψ (e (0,y)) from hxy)))
  have hfg (x : ZMod m) (y : ZMod n) : ψ (e (x,y)) = f x * g y := by
    change _ = ψ (e (x,0)) * ψ (e (0,y))
    rw [← AddChar.map_add_eq_mul, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hs (x : ZMod m) (y : ZMod n) : ψ ((e (x,y)) ^ 2) = f (x^2) * g (y^2) := by
    rw [← map_pow, show (x,y) ^ 2 = (x^2,y^2) by simp only [sq]; rfl, hfg]
  refine (sum_product_equiv e.toEquiv _ (fun x => f (x^2)) (fun y => g (y^2)) hs).trans ?_
  rw [hm f hf, hn g hg]
  symm
  apply sum_product_equiv e.toEquiv
  intro x y
  change jacobiValue (m*n) (e (x,y)) * ψ (e (x,y)) = _
  rw [crt_jacobi h, hfg, mul_mul_mul_comm]

theorem jacobi_square_sum (ho : Odd n) (hs : Squarefree n)
    (ψ : AddChar (ZMod n) ℂ) (hψ : Function.Injective ψ) :
    ∑ x, ψ (x^2) = ∑ x, jacobiValue n x * ψ x := by
  suffices ∀ n : ℕ, ∀ [NeZero n], Odd n → Squarefree n → SumIdentity n from
    this n ho hs ψ hψ
  intro r
  induction r using Nat.recOnMul with
  | zero => intro h; exact (h.out rfl).elim
  | one =>
    intro _ _ _ ψ _
    simp [jacobiValue, jacobiSym.one_right]
    exact congrArg ψ (Subsingleton.elim _ _)
  | prime p hp =>
    intro _ ho _
    exact prime_identity hp ho
  | mul a b ha hb =>
    intro _ ho hs
    obtain ⟨ho₁,ho₂⟩ := Nat.odd_mul.mp ho
    have : NeZero a := ⟨ho₁.pos.ne'⟩
    have : NeZero b := ⟨ho₂.pos.ne'⟩
    have h := Nat.coprime_of_squarefree_mul hs
    obtain ⟨hs₁,hs₂⟩ := (Nat.squarefree_mul h).mp hs
    exact mul_identity h (ha ho₁ hs₁) (hb ho₂ hs₂)

#print axioms jacobi_square_sum

end PrimeTwists.Moment
