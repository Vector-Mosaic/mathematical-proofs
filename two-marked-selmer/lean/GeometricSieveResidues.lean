import GeometricSieveBad

/-!
# Counting singular reductions at one prime

Keep the same monic projection as in the geometric sieve. A box of
radius a fixed multiple of p allows only a bounded number of lifts
of each residue. The estimate includes reductions at all primes, since
the projection is required to be injective only on integer points.
-/

noncomputable section
open Polynomial Finset
open scoped Classical

namespace TwoMarked.GeometricSieve
open Orbit SingularFlags

variable {d k n p : ℕ}

private def width (a : Fin k → Fin n → ℤ) : ℕ :=
  univ.sup (fun i => ∑ j, (a i j).natAbs)

private lemma widthBound (a : Fin k → Fin n → ℤ) (U : ℕ) {x : Fin n → ℤ}
    (hx : ∀ j, (x j).natAbs ≤ U) (i : Fin k) :
    (coords a x i).natAbs ≤ width a * U :=
  (coordsBound a U hx i).trans
    (Nat.mul_le_mul_right _ (le_sup (f:=fun i => ∑ j, (a i j).natAbs) (mem_univ i)))

theorem singleProjection (b : Fin d → Fin n → ℤ) (z : Fin k → Fin n → ℤ)
    (P : Fin k → (MvPolynomial (Fin d) ℤ)[X])
    (hi : Function.Injective (fun x => (coords b x, coords z x)))
    (hm : ∀ i, (P i).Monic) :
    ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∀ s : Finset (Fin n → ℤ),
      (∀ x ∈ s, (∀ j, (x j).natAbs ≤ 3*p) ∧
        ∀ i, p ∣ (MvPolynomial.eval x (liftEquation b (z i) (P i))).natAbs) →
      s.card ≤ K*p^d := by
  let A := 6 * max (width b) (width z) + 1
  let D := univ.sup fun i => (P i).natDegree
  refine ⟨((A+1)*D)^k * A^d,?_⟩
  intro p hp s hs
  let U := max (width b) (width z) * (3*p)
  have hW : 2*U+1 ≤ A*p := by
    unfold A U
    have hp' := hp.pos
    nlinarith
  have hb (x) (hx : x ∈ s) : coords b x ∈ baseBox d U :=
    mem_baseBox.mpr fun i => (widthBound b _ (hs x hx).1 i).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hz (x) (hx : x ∈ s) (i) : (coords z x i).natAbs ≤ U :=
    (widthBound z _ (hs x hx).1 i).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hcard : (baseBox d U).card ≤ A^d*p^d := by
    rw [card_baseBox, ← mul_pow]
    exact Nat.pow_le_pow_left hW _
  rw [mul_assoc]
  refine (card_le_mul_card_image_of_maps_to hb (((A+1)*D)^k) ?_).trans
    (Nat.mul_le_mul_left _ hcard)
  intro y hy
  let f := fun i => (P i).map (MvPolynomial.eval y)
  let g := fun x i => (coords z x i + U).toNat
  have hg (x) (hx : x ∈ s) (i) : -(U:ℤ) + g x i = coords z x i := by
    have := hz x hx i
    unfold g
    omega
  have hd : ∀ i, (f i).natDegree ≤ D :=
    fun i => natDegree_map_le.trans (le_sup (f:=fun j => (P j).natDegree) (mem_univ i))
  have hdiv : (2*U+1)/p ≤ A := (Nat.div_le_div_right hW).trans_eq (Nat.mul_div_cancel _ hp.pos)
  refine le_trans (b:=(residueBox (2*U+1) (-(U:ℤ)) f p).card) ?_
    ((residueBox_bound _ f (fun i => (hm i).map _) hd hp).trans (by gcongr))
  apply card_le_card_of_injOn g
  · intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,?_⟩
    · have := hz x hx i
      unfold g
      omega
    have he := (hs x hx).2 i
    rw [eval_liftEquation b z i, hxy] at he
    rw [hg x hx]
    exact he
  · intro x hx w hw he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    apply hi
    refine Prod.ext (hx'.trans hw'.symm) ?_
    change coords z x = coords z w
    funext i
    rw [← hg x hx, ← hg w hw, he]


def Critical (B : Mat (ZMod p)) : Prop :=
  delta B = 0 ∧ tangent B (direction (ZMod p)) = 0

lemma Exceptional.critical {B : Mat (ZMod p)} (h : Exceptional B) : Critical B :=
  ⟨h.1, by_contra fun hn => h.2 ⟨h.1, _, hn⟩⟩

private lemma critical_equations {B : Mat ℤ}
    (h : Critical ((Int.castRingHom (ZMod p)).mapMatrix B)) :
    ∀ Q ∈ crit (d:=14) family, p ∣ (MvPolynomial.eval (encode B) Q).natAbs := by
  intro Q hQ
  let φ := Int.castRingHom (ZMod p)
  apply Int.natCast_dvd.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change φ _ = 0
  rcases Set.mem_insert_iff.mp hQ with rfl | hQ
  · rw [(encode_eval B).1, map_delta]
    exact h.1
  obtain rfl := Set.mem_singleton_iff.mp hQ
  rw [(encode_eval B).2, tangent_map, direction_map]
  exact h.2

/-- The larger directional critical set already has codimension-two size. -/
theorem critical_card :
    ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∀ s : Finset (Mat (ZMod p)),
      (∀ B ∈ s, Critical B) → s.card ≤ K * p^14 := by
  obtain ⟨b,z,P,hi,hm,he⟩ := repeated_normalization (d:=14) family (m:=24) (c:=860672)
    (by decide) family_top.1 family_top.2 (by decide) family_resultant
  obtain ⟨K,hK⟩ := singleProjection b z P hi hm
  refine ⟨K,?_⟩
  intro p hp s hs
  let : NeZero p := ⟨hp.ne_zero⟩
  let lift := fun B : Mat (ZMod p) => Matrix.of fun i j => ((B i j).val:ℤ)
  have hl (B) : (Int.castRingHom (ZMod p)).mapMatrix (lift B) = B := by
    apply Matrix.ext
    intro i j
    change (((B i j).val:ℤ) : ZMod p) = B i j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective lift := Function.LeftInverse.injective hl
  rw [← card_image_of_injective s (encode_injective.comp hinj)]
  apply hK p hp
  intro x hx
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
  refine ⟨encode_bound (B:=lift B) ?_, ?_⟩
  · intro i j
    exact (ZMod.val_lt (B i j)).le
  intro i
  have h : Critical ((Int.castRingHom (ZMod p)).mapMatrix (lift B)) := by rw [hl]; exact hs B hB
  exact reduceCertificate (S:=crit (d:=14) family) (e:=1) (c:=1)
    (by simpa only [map_one, one_mul, pow_one] using he i) one_ne_zero hp hp.one_lt
    (critical_equations h)

end TwoMarked.GeometricSieve

#print axioms TwoMarked.GeometricSieve.critical_card
