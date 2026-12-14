import CommonImages

/-!
# Replacing either discriminant by a signed prime

One infinite-order genus sum suffices. A bound on the rank for every
infinite-order sum forces the two rational twists to have ranks adding
to one. Holding one factor fixed then propagates the rank of the other
factor to a Chebotarev class. The two classes may differ.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve OrderTate
open ComplexAdic

variable {C : CMCollection} {B : ShortCurve} {D d : ℤ}

def RankBound (B : ShortCurve) (C : CMCollection) : Prop :=
  ∀ D d, HeegnerPair (conductor B) D d → ∀ Y : ClassPoint B D d,
    C B D d Y → addOrderOf Y.point = 0 → ∀ (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0),
      (B.twist D hD).rank + (B.twist d hd).rank ≤ 1

theorem sum_eq_one (bound : RankBound B C) (h : HeegnerPair (conductor B) D d)
    (Y : ClassPoint B D d) (hC : C B D d Y) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 := by
  refine le_antisymm (bound D d h Y hC hy hD hd) (Cardinal.one_le_iff_pos.mpr ?_)
  have hc := Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding)
    (h.imag.trans (by decide))
  rcases Tate.biquadratic_descent B hD hd Y.qD Y.qd Y.point cc hc Y.eigen hy with
    ⟨R,hR,_⟩ | ⟨R,hR,_⟩
  · exact lt_of_lt_of_le (rank_of_nontorsion _ R hR) le_self_add
  · exact lt_of_lt_of_le (rank_of_nontorsion _ R hR) le_add_self

theorem alternatives {a b : Cardinal} (h : a + b = 1) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  rcases Cardinal.le_one_iff.mp (le_self_add.trans h.le : a ≤ 1) with ha | ha
  · left
    exact ⟨ha, by simpa [ha] using h⟩
  right
  refine ⟨ha, ?_⟩
  by_contra hn
  have hc : (1 : Cardinal) + 1 ≤ 1 := (add_le_add ha.ge
    (Cardinal.one_le_iff_ne_zero.mpr hn)).trans h.le
  exact (by norm_num : ¬ (1 : Cardinal) + 1 ≤ 1) hc

theorem same_complement {a b b' : Cardinal} (h : a + b = 1) (h' : a + b' = 1) :
    b = b' := by
  rcases alternatives h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rcases alternatives h' with ⟨ha',hb'⟩ | ⟨ha',hb'⟩ <;>
    simp_all

/-- Keep the sign of d and the local square classes of its magnitude. -/
def AtRank (B : ShortCurve) (M : ℕ) (d : ℤ) (j : Cardinal) : Prop :=
  ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors d.natAbs p ∧
    ∃ hp : p.Prime, (if 0 < d then B.primeTwist p hp else B.negPrimeTwist p hp).rank = j

theorem replace_factor (hnf : NewformInput embedding)
    (red : LocalLifts B C) (bound : RankBound B C)
    (h : HeegnerPair (conductor B) D d) (Y : ClassPoint B D d)
    (hC : C B D d Y) (hy : addOrderOf Y.point = 0) (hd : (d : ℚ) ≠ 0)
    {M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M) :
    AtRank B M d (B.twist d hd).rank := by
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast Y.qD.nonzero
  obtain ⟨ε,m,rfl⟩ := signed_index Y.qd.nonzero
  rw [SeedWindow.abs_mul] at hc
  have hsum := sum_eq_one bound h Y hC hy hD hd
  have ht := SeedWindow.from_seed hnf (Canonical.conductor_ne B) hM h8 hN hc h Y hC hy
    (red _ _ h Y hC)
  unfold AtRank
  rw [SeedWindow.abs_mul]
  apply ht.mono
  rintro p hp ⟨hp',hl,H,X,hX,hx⟩
  refine ⟨hp',hl,hp,?_⟩
  have he : (((ε : ℤ) * p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast X.qd.nonzero
  have hr := same_complement (sum_eq_one bound H X hX hx hD he) hsum
  have hm : m ≠ 0 := by rintro rfl; simp at hd
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [ShortCurve.primeTwist, Nat.pos_of_ne_zero hm] using hr
  · simpa [ShortCurve.negPrimeTwist, not_lt_of_ge (Int.natCast_nonneg m)] using hr

theorem at_both (hnf : NewformInput embedding) (red : LocalLifts B C)
    (rev : Reversible C) (bound : RankBound B C)
    (h : HeegnerPair (conductor B) D d) (hb : 2 < d.natAbs) (Y : ClassPoint B D d)
    (hC : C B D d Y) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
      AtRank B M d (B.twist d hd).rank ∧ AtRank B M' D (B.twist D hD).rank :=
  ⟨sum_eq_one bound h Y hC hy hD hd,
    replace_factor hnf red bound h Y hC hy hd hM h8 hN hc,
    replace_factor hnf red bound (reverse_pair h hb) (mirror Y)
      (rev B D d h hb Y hC) hy hD hM' h8' hN' hc'⟩

def SignedRank (B : ShortCurve) (j : Cardinal) : Prop :=
  PrimeProportion (fun p => ∃ hp : p.Prime,
    (B.primeTwist p hp).rank = j ∨ (B.negPrimeTwist p hp).rank = j)

theorem AtRank.signed {M : ℕ} {j : Cardinal} (h : AtRank B M d j) : SignedRank B j := by
  apply h.proportion.mono
  rintro p _ ⟨_,_,hp,hj⟩
  refine ⟨hp,?_⟩
  split at hj
  · exact Or.inl hj
  · exact Or.inr hj

theorem silverman_of_both {M M' : ℕ} {i j : Cardinal} (h : i + j = 1)
    (a : AtRank B M d j) (b : AtRank B M' D i) : SignedSilverman B := by
  have hz : SignedRank B 0 ∧ SignedRank B 1 := by
    rcases alternatives h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨b.signed,a.signed⟩
    · exact ⟨a.signed,b.signed⟩
  refine ⟨hz.1, ?_⟩
  apply hz.2.mono
  rintro p _ ⟨hp,hp'⟩
  refine ⟨hp, hp'.imp (fun he => ?_) (fun he => ?_)⟩ <;> rw [he] <;> exact zero_lt_one

#print axioms at_both
#print axioms silverman_of_both
end PrimeTwists.Varying
