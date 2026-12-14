import KDNoBoth
import KDPart
import SinglePair

/-!
# Signed prime twists from the first layers of a genus sum

An infinite projection gives positive rank on the varying twist. Its
image on the fixed twist affords the imaginary quadratic character,
so the first layers force every rational point there to be torsion.
The resulting dichotomy transfers with the full sum even if the
projection that survives at a prime is not specified in advance.
-/

noncomputable section
namespace PrimeTwists.Descent
open scoped Classical WeierstrassCurve
open Canonical Varying ComplexAdic

variable {B : ShortCurve} {D d : ℤ} {X : Images} {τ : Types}

/-- First rows for each full genus sum, before either projection. -/
def RowLaw (B : ShortCurve) (X : Images) : Prop :=
  ∀ (D d : ℤ) (S : Sheet B D d) (κ : QuadraticAction (D*d)), Rows B (S.value X) κ.χ

/-- A surviving projection gives both the rank-zero and the positive-rank conclusions. -/
theorem ranks_of_part (Y : ClassPoint B D d) (h : D * d < 0)
    (hr : Rows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf (part Y) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank = 0 ∧ 0 < (B.twist d hd).rank := by
  refine ⟨?_, rank_of_part Y hd (part_eigen Y h) hy⟩
  let e := (Tate.twistEquiv B hD Y.qD).symm
  have he : addOrderOf (e (part Y)) = 0 :=
    (addOrderOf_injective e.toAddMonoidHom e.injective (part Y)).trans hy
  have ht := first_layers_torsion (B.twist D hD) (D*d) (Y.qD.mul Y.qd) h _ he
    (part_twist_eigen Y h hD) (part_layers Y h hD hr)
  apply rank_eq_zero_iff.mpr
  intro R
  exact ⟨(addOrderOf R : ℤ), by exact_mod_cast ht R,
    by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩

/-- Reversing the projection uses the same rows. This step requires
no lower bound on either absolute discriminant. -/
theorem rank_dichotomy (Y : ClassPoint B D d) (h : D * d < 0)
    (hr : Rows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank = 0 ↔ 0 < (B.twist d hd).rank := by
  rcases either_part Y h hy with hp | hp
  · obtain ⟨hz,ha⟩ := ranks_of_part Y h hr hp hD hd
    exact iff_of_true hz ha
  have hm : Rows B (mirror Y).point ((mirror Y).qD.mul (mirror Y).qd).χ := by
    rw [mirror_point, mirror_qD, mirror_qd, QuadraticAction.mul_χ, mul_comm]
    rwa [QuadraticAction.mul_χ] at hr
  obtain ⟨hz,ha⟩ := ranks_of_part (mirror Y) (by rwa [mul_comm]) hm hp hd hD
  exact iff_of_false ha.ne' (not_lt_of_ge hz.le)

theorem RowLaw.dichotomy (law : RowLaw B X) (Y : ClassPoint B D d)
    (hC : collection X B D d Y) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank = 0 ↔ 0 < (B.twist d hd).rank := by
  obtain ⟨S,R,Z,a,rfl⟩ := hC
  apply rank_dichotomy _ (S.h.imag.trans (by decide)) _ hy
  have he : S.value X = (Z.toClass a).point := (S.value_eq R X).trans Z.h
  rw [← he]
  exact law _ _ S _

/-- A prime class with prescribed sign and local square classes, indexed
by the proposition that the corresponding twist has rank zero. -/
def AtZeroIff (B : ShortCurve) (M : ℕ) (d : ℤ) (P : Prop) : Prop :=
  ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors d.natAbs p ∧
    ∃ hp : p.Prime, ((if 0 < d then B.primeTwist p hp else B.negPrimeTwist p hp).rank = 0 ↔ P)

/-- Fixing the first twist determines whether the rank of the second vanishes.
Only the full sum has to remain nontorsion. -/
theorem replace_zero_iff (hnf : NewformInput embedding)
    (red : LocalLifts B (collection X)) (law : RowLaw B X)
    (h : HeegnerPair (conductor B) D d) (Y : ClassPoint B D d)
    (hC : collection X B D d Y) (hy : addOrderOf Y.point = 0) (hd : (d : ℚ) ≠ 0)
    {M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M) :
    AtZeroIff B M d ((B.twist d hd).rank = 0) := by
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast Y.qD.nonzero
  obtain ⟨ε,m,rfl⟩ := signed_index Y.qd.nonzero
  rw [SeedWindow.abs_mul] at hc
  have hs := law.dichotomy Y hC hy hD hd
  have ht := SeedWindow.from_seed hnf (conductor_ne B) hM h8 hN hc h Y hC hy (red _ _ h Y hC)
  unfold AtZeroIff
  rw [SeedWindow.abs_mul]
  apply ht.mono
  rintro p hp ⟨hp',hl,_,Y',hC',hy'⟩
  refine ⟨hp',hl,hp,?_⟩
  have he : (((ε : ℤ) * p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Y'.qd.nonzero
  have hr := not_congr ((law.dichotomy Y' hC' hy' hD he).symm.trans hs)
  simp only [pos_iff_ne_zero, not_not] at hr
  have hm : m ≠ 0 := by rintro rfl; simp at hd
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [ShortCurve.primeTwist, Nat.pos_of_ne_zero hm] using hr
  · simpa [ShortCurve.negPrimeTwist, not_lt_of_ge (Int.natCast_nonneg m)] using hr

/-- Two independently prescribed moduli give prime classes for both twist signs. -/
theorem class_signs (hnf : NewformInput embedding)
    (split : FrobeniusAt B X) (inert : ReductionAt B τ X) (law : RowLaw B X)
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    ((B.twist D hD).rank = 0 ↔ 0 < (B.twist d hd).rank) ∧
      AtZeroIff B M d ((B.twist d hd).rank = 0) ∧
      AtZeroIff B M' D ((B.twist D hD).rank = 0) := by
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  let a := artin_at split
  have red := local_reduction (geometry_at inert).lifts
  have hC : collection X B D d (Z.toClass a) := ⟨S,R,Z,a,rfl⟩
  have he : S.value X = (Z.toClass a).point := (S.value_eq R X).trans Z.h
  rw [he] at hy
  exact ⟨law.dichotomy _ hC hy hD hd,
    replace_zero_iff hnf red law S.h _ hC hy hd hM h8 hN hc,
    replace_zero_iff hnf red law (reverse_pair S.h hb) (mirror (Z.toClass a))
      (reversible X B D d S.h hb _ hC) hy hD hM' h8' hN' hc'⟩

theorem AtZeroIff.zero {M : ℕ} {P : Prop} (h : AtZeroIff B M d P) (hP : P) :
    PrimeProportion (fun p => ∃ hp : p.Prime,
      (B.primeTwist p hp).rank = 0 ∨ (B.negPrimeTwist p hp).rank = 0) := by
  apply h.proportion.mono
  rintro p _ ⟨_,_,hp,hz⟩
  refine ⟨hp,?_⟩
  split at hz
  · exact Or.inl (hz.mpr hP)
  · exact Or.inr (hz.mpr hP)

theorem AtZeroIff.positive {M : ℕ} {P : Prop} (h : AtZeroIff B M d P) (hP : ¬ P) :
    PrimeProportion (fun p => ∃ hp : p.Prime,
      0 < (B.primeTwist p hp).rank ∨ 0 < (B.negPrimeTwist p hp).rank) := by
  apply h.proportion.mono
  rintro p _ ⟨_,_,hp,hz⟩
  refine ⟨hp,?_⟩
  split at hz
  · exact Or.inl (pos_iff_ne_zero.mpr (mt hz.mp hP))
  · exact Or.inr (pos_iff_ne_zero.mpr (mt hz.mp hP))

theorem signed_of_rows (hnf : NewformInput embedding)
    (split : FrobeniusAt B X) (inert : ReductionAt B τ X) (law : RowLaw B X)
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value X) = 0) :
    SignedSilverman B := by
  have hM : 0 < 8 * conductor B := Nat.mul_pos (by decide)
    (Nat.pos_of_ne_zero (conductor_ne B))
  have hN := Nat.primeFactors_mono (dvd_mul_left (conductor B) 8) hM.ne'
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast S.h.fixed.ne_zero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast S.h.varying.ne_zero
  obtain ⟨hr,h₁,h₂⟩ := class_signs hnf split inert law S hb hy hD hd hM
    (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) S.h) hM (dvd_mul_right _ _) hN
    (pair_avoids (conductor_ne B) (reverse_pair S.h hb))
  by_cases hz : (B.twist d hd).rank = 0
  · exact ⟨h₁.zero hz, h₂.positive (mt hr.mp (not_lt_of_ge hz.le))⟩
  · exact ⟨h₂.zero (hr.mpr (pos_iff_ne_zero.mpr hz)), h₁.positive hz⟩

#print axioms ranks_of_part
#print axioms rank_dichotomy
#print axioms RowLaw.dichotomy
#print axioms replace_zero_iff
#print axioms class_signs
#print axioms AtZeroIff.zero
#print axioms AtZeroIff.positive
#print axioms signed_of_rows

end PrimeTwists.Descent
