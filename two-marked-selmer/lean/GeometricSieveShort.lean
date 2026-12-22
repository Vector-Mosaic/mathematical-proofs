import GeometricSieveResidues

/-!
# The two short-prime residue tests

Count a tensor modulo p² if its discriminant vanishes modulo p², or
if its reduction is singular on the discriminant hypersurface. For the
larger directional critical set we charge every lift. In each remaining
fibre along the fixed direction the derivative is a unit and there is
at most one lift per residue root.
-/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace TwoMarked.GeometricSieve
open Orbit SingularFlags

variable {p : ℕ}

/-- Reduction from the square modulus. -/
def red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) _

lemma red_val [NeZero p] (a : ZMod (p^2)) : red p a = (a.val:ZMod p) := by
  rw [red, ZMod.castHom_apply, ZMod.cast_eq_val]

lemma kernel_square [NeZero p] (a : ZMod (p^2)) (h : red p a = 0) : a^2 = 0 := by
  rw [red_val, CharP.cast_eq_zero_iff (ZMod p) p] at h
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_pow, CharP.cast_eq_zero_iff _ (p^2)]
  exact pow_dvd_pow_of_dvd h 2

lemma unit_of_nonzero (hp : p.Prime) (a : ZMod (p^2)) (h : red p a ≠ 0) : IsUnit a := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [red_val, Ne, CharP.cast_eq_zero_iff (ZMod p) p] at h
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr h).pow_left 2).symm

theorem lift_unique (hp : p.Prime) (F : (ZMod (p^2))[X]) {a b : ZMod (p^2)}
    (ha : F.eval a = 0) (hb : F.eval b = 0)
    (hd : red p ((derivative F).eval a) ≠ 0) (he : red p a = red p b) : a = b := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hs : (b-a)^2 = 0 := kernel_square _ (by rw [map_sub, he, sub_self])
  have h := F.eval_add_of_sq_eq_zero a (b-a) hs
  rw [add_sub_cancel, hb, ha, zero_add, ← mul_zero ((derivative F).eval a)] at h
  exact (sub_eq_zero.mp (((unit_of_nonzero hp _ hd).mul_left_cancel h).symm)).symm

lemma digit_unique [NeZero p] {a b : ZMod (p^2)} (he : red p a = red p b)
    (hd : a.val / p = b.val / p) : a = b := by
  rw [red_val,red_val] at he
  have hr : a.val % p = b.val % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  apply ZMod.val_injective
  have h := Nat.div_add_mod b.val p
  rw [← hd,← hr, Nat.div_add_mod] at h
  exact h

lemma fibre_bound (hp : p.Prime) (s : Finset (Mat (ZMod (p^2)))) (B : Mat (ZMod p))
    (hs : ∀ A ∈ s, (red p).mapMatrix A = B) : s.card ≤ p^16 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let digit := fun A : Mat (ZMod (p^2)) => fun i j => (A i j).val / p
  let digits := Fintype.piFinset fun _i : Fin 4 => Fintype.piFinset fun _j : Fin 4 => range p
  have hc : digits.card = p^16 := by
    simp [digits, Fintype.card_piFinset, ← pow_mul]
  rw [← hc]
  apply card_le_card_of_injOn digit
  · intro A _
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
    simpa only [pow_two] using ZMod.val_lt (A i j)
  intro A hA D hD he
  apply Matrix.ext
  intro i j
  exact digit_unique (congrFun (congrFun ((hs A hA).trans (hs D hD).symm) i) j)
    (congrFun (congrFun he i) j)


variable {R : Type} [CommRing R]

def parallel (B : Mat R) : Fin 15 → R := tailEntries (B - B 0 0 • direction R)

lemma recover_parallel (B : Mat R) :
    base (parallel B) + B 0 0 • direction R = B := by
  rw [parallel, base_tail _ (by simp [direction]), sub_add_cancel]

lemma simple_bound (hp : p.Prime) (s : Finset (Mat (ZMod (p^2))))
    (hs : ∀ B ∈ s, delta B = 0 ∧ tangent ((red p).mapMatrix B) (direction (ZMod p)) ≠ 0) :
    s.card ≤ 24*p^30 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : (univ : Finset (Fin 15 → ZMod (p^2))).card = p^30 := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  rw [← hc]
  refine card_le_mul_card_image_of_maps_to (f:=parallel)
    (fun _ _ => mem_univ _) 24 ?_
  intro y _
  let D := direction (ZMod (p^2))
  let F := pencil (base y) D
  let T := s.filter fun B => parallel B = y
  have hf : ∀ B ∈ T, F.eval (B 0 0) = 0 ∧ red p ((derivative F).eval (B 0 0)) ≠ 0 := by
    intro B hB
    obtain ⟨hb,he⟩ := mem_filter.mp hB
    have hr : base y + B 0 0 • D = B := by rw [← he]; exact recover_parallel B
    unfold F
    rw [pencil_eval, pencil_derivative, hr, tangent_map, direction_map]
    exact hs B hb
  have hroots := (Multiset.toFinset_card_le (F.map (red p)).roots).trans
    ((card_roots_map_le_natDegree F).trans (pencil_degree _ _).1)
  refine le_trans ?_ hroots
  apply card_le_card_of_injOn (fun B => red p (B 0 0))
  · intro B hb
    have hne : F.map (red p) ≠ 0 := by
      intro h
      have ht := (hf B hb).2
      rw [← eval_map_apply, ← derivative_map, h, map_zero, eval_zero] at ht
      contradiction
    change red p (B 0 0) ∈ (F.map (red p)).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_map_apply,
      (hf B hb).1, map_zero]
  intro B hB A hA he
  have ht := lift_unique hp F (hf B hB).1 (hf A hA).1 (hf B hB).2 he
  have h := recover_parallel B
  rw [(mem_filter.mp hB).2, ← (mem_filter.mp hA).2, ht, recover_parallel] at h
  exact h.symm

/-- The combined short-prime events have density at most C/p² in the
    full residue space of tensors modulo p². -/
theorem short_card :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ s : Finset (Mat (ZMod (p^2))),
      (∀ B ∈ s, delta B = 0 ∨ Exceptional ((red p).mapMatrix B)) →
      s.card ≤ C * p^30 := by
  obtain ⟨K,hK⟩ := critical_card
  refine ⟨K+24,?_⟩
  intro p hp s hs
  let T : Mat (ZMod (p^2)) → Mat (ZMod p) := (red p).mapMatrix
  let f := fun B => Critical (T B)
  let t := (s.filter f).image T
  have ht : t.card ≤ K*p^14 := by
    apply hK p hp
    intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (mem_filter.mp hB).2
  have ha : (s.filter f).card ≤ K*p^30 := by
    have hm : ∀ B ∈ s.filter f, T B ∈ t := fun _ hb => mem_image_of_mem T hb
    refine (card_le_mul_card_image_of_maps_to hm (p^16) ?_).trans
      ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))
    intro A _
    exact fibre_bound hp _ A fun B hB => (mem_filter.mp hB).2
  have hb : (s.filter fun B => ¬ f B).card ≤ 24 * p^30 := by
    apply simple_bound hp
    intro B hB
    obtain ⟨hB,hn⟩ := mem_filter.mp hB
    rcases hs B hB with hd | he
    · refine ⟨hd, fun h => hn ⟨?_,h⟩⟩
      unfold T
      rw [← map_delta,hd,map_zero]
    exact False.elim (hn he.critical)
  rw [add_mul, ← card_filter_add_card_filter_not f]
  exact Nat.add_le_add ha hb

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.short_card
