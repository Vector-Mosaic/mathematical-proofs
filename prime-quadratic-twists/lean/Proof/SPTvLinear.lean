import Mathlib

/-!
# Negation from two independent transvections

An element of order p in characteristic p gives a fixed vector which is also
a nonzero displacement. If the image moves its line, the conjugate gives
a second such vector. Powers of the two elements then give the two elementary
shears in a common basis.
-/

namespace PrimeTwists.ShaProof

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

private theorem last_displacement (N : Module.End (ZMod p) V) (n : ℕ) (u : V)
    (hu : N u ≠ 0) (hn : (N^n) u = 0) : ∃ v, N v ≠ 0 ∧ N (N v) = 0 := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hn
    exact (hu (by rw [hn, map_zero])).elim
  | succ n ih =>
    by_cases hv : N (N u) = 0
    · exact ⟨u, hu, hv⟩
    · rw [pow_succ, mul_apply_eq_comp] at hn
      exact ih (N u) hv hn

private theorem fixed_displacement (A : V ≃ₗ[ZMod p] V) (ho : orderOf A = p) :
    ∃ x u : V, x ≠ 0 ∧ A x = x ∧ A u = u + x := by
  have ha : A ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ho
    exact (Fact.out : p.Prime).ne_one ho.symm
  let N := A.toLinearMap - (1 : Module.End (ZMod p) V)
  obtain ⟨u,hu⟩ : ∃ u, N u ≠ 0 := by
    by_contra! he
    apply ha
    apply LinearEquiv.ext
    exact fun u => sub_eq_zero.mp (he u)
  let : Nontrivial V := ⟨N u, 0, hu⟩
  let ι := algebraMap (ZMod p) (Module.End (ZMod p) V)
  let : CharP (Module.End (ZMod p) V) p :=
    ⟨fun n => by
      rw [← map_natCast ι, map_eq_zero_iff _ ι.injective, CharP.cast_eq_zero_iff (ZMod p) p]⟩
  have hp : (A.toLinearMap : Module.End (ZMod p) V)^p = 1 := by
    have hp' : A^p = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho)
    apply LinearMap.ext
    intro v
    rw [pow_apply_eq_iterate]
    change (⇑A)^[p] v = v
    rw [← pow_apply_eq_iterate A, hp']
    rfl
  have hN : N^p = 0 := by
    unfold N
    rw [sub_pow_char_of_commute p (Commute.one_right _), hp, one_pow,
      sub_self]
  obtain ⟨v, hv, hw⟩ := last_displacement N p u hu (by rw [hN]; rfl)
  refine ⟨N v, v, hv, sub_eq_zero.mp hw, ?_⟩
  change A v = v + (A v - v)
  abel

private theorem independent_coefficients {x y : V}
    (hx : x ≠ 0) (hy : ∀ c : ZMod p, y ≠ c • x) {a b : ZMod p}
    (he : a • x = b • y) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    apply hy (b⁻¹ * a)
    rw [mul_smul, he, inv_smul_smul₀ hn]
  rw [hb, zero_smul] at he
  exact ⟨(smul_eq_zero.mp he).resolve_right hx, hb⟩

private theorem span_pair [Finite V] (hcard : Nat.card V = p^2) {x y : V}
    (hx : x ≠ 0) (hy : ∀ c : ZMod p, y ≠ c • x) (v : V) :
    ∃ a b : ZMod p, v = a • x + b • y := by
  let f : ZMod p × ZMod p → V := fun z => z.1 • x + z.2 • y
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change a • x + b • y = c • x + d • y at h
    have he : (a-c) • x = (d-b) • y := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, h, add_comm]
    obtain ⟨h₁,h₂⟩ := independent_coefficients hx hy he
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂).symm
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi, by rw [Nat.card_prod, Nat.card_zmod, hcard, sq]⟩
  obtain ⟨⟨a,b⟩,he⟩ := hb.2 v
  exact ⟨a, b, he.symm⟩

private theorem shear_power (A : V ≃ₗ[ZMod p] V) {x y u : V} (hx : x ≠ 0)
    (hf : A x = x) (hu : A u = u + x)
    (hspan : ∀ v : V, ∃ a b : ZMod p, v = a • x + b • y) :
    ∃ n : ℕ, (A^n) x = x ∧ (A^n) y = y + x := by
  obtain ⟨a, b, he⟩ := hspan u
  have hb : b • (A y - y) = x := by
    rw [he, map_add, map_smul, map_smul, hf, add_assoc] at hu
    rw [smul_sub, add_left_cancel hu, add_sub_cancel_left]
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h, zero_smul] at hb
    exact hx hb.symm
  have hd : A (A y - y) = A y - y := by
    apply smul_right_injective V hb₀
    dsimp only
    rw [← map_smul, hb, hf]
  have hp (n : ℕ) : (A^n) x = x ∧ (A^n) y = y + n • (A y - y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1, ih.2, hf, map_add,
        map_nsmul, hd, succ_nsmul]
      exact ⟨rfl, by abel⟩
  refine ⟨b.val, (hp _).1, ?_⟩
  rw [(hp _).2, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, hb]

private theorem two_shears (U B : V ≃ₗ[ZMod p] V) {x y : V}
    (hU : U x = x) (hU' : U y = y + x) (hB : B y = y) (hB' : B x = x + y)
    (hspan : ∀ v : V, ∃ a b : ZMod p, v = a • x + b • y) (v : V) :
    ((U * B⁻¹ * U)^2) v = -v := by
  have hi (z : V) : B⁻¹ (B z) = z := by rw [← mul_apply_eq_comp, inv_mul_cancel, one_apply_eq_self]
  have h₁ : B⁻¹ x = x - y := by
    have hh := hi (x-y)
    rwa [map_sub, hB, hB', add_sub_cancel_right] at hh
  have h₂ : B⁻¹ (y+x) = x := by rw [add_comm, ← hB', hi]
  let S := U * B⁻¹ * U
  have hx : S x = -y := by
    rw [show S = U * B⁻¹ * U from rfl, mul_apply_eq_comp, hU, mul_apply_eq_comp, h₁,
      map_sub, hU, hU']
    abel
  have hy : S y = x := by
    rw [show S = U * B⁻¹ * U from rfl, mul_apply_eq_comp, hU', mul_apply_eq_comp, h₂, hU]
  obtain ⟨a,b,hv⟩ := hspan v
  change (S^2) v = -v
  rw [hv, sq, mul_apply_eq_comp]
  simp only [map_add, map_smul, hx, hy, map_neg, smul_neg, neg_add]

/-- An irreducible image of order divisible by the characteristic contains
negation. The hypothesis on lines uses only single-vector scalar multiples. -/
theorem image_neg_of_dvd [Finite V] (H : Subgroup (V ≃ₗ[ZMod p] V)) (hcard : Nat.card V = p^2)
    (hmoves : ∀ x : V, x ≠ 0 → ∃ g ∈ H, ∀ c : ZMod p, g x ≠ c • x)
    (hd : p ∣ Nat.card H) : ∃ g ∈ H, ∀ v : V, g v = -v := by
  let : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective (fun e => (e : V → V))
    (fun e f h => LinearEquiv.ext (congrFun h))
  obtain ⟨A, hA⟩ := exists_prime_orderOf_dvd_card' p hd
  obtain ⟨x,u,hx,hf,hu⟩ := fixed_displacement A.val ((Subgroup.orderOf_coe A).trans hA)
  obtain ⟨g,hg,hy⟩ := hmoves x hx
  have hs := span_pair hcard hx hy
  have hs' (v : V) : ∃ a b : ZMod p, v = a • g x + b • x := by
    obtain ⟨a,b,he⟩ := hs v
    exact ⟨b,a,he.trans (add_comm _ _)⟩
  obtain ⟨n,hU,hU'⟩ := shear_power A.val hx hf hu hs
  let C := g * A.val * g⁻¹
  have hC : C ∈ H := H.mul_mem (H.mul_mem hg A.property) (H.inv_mem hg)
  have he (w : V) : C (g w) = g (A.val w) := by
    rw [← mul_apply_eq_comp, show C * g = g * A.val from inv_mul_cancel_right _ _,
      mul_apply_eq_comp]
  obtain ⟨m,hB,hB'⟩ := shear_power (x := g x) (u := g u) C
    ((map_ne_zero_iff _ g.injective).mpr hx) (by rw [he, hf]) (by rw [he, hu, map_add]) hs'
  have hn := H.pow_mem A.property n
  have hm := H.pow_mem hC m
  exact ⟨_, H.pow_mem (H.mul_mem (H.mul_mem hn (H.inv_mem hm)) hn) 2,
    two_shears _ _ hU hU' hB hB' hs⟩

end PrimeTwists.ShaProof
