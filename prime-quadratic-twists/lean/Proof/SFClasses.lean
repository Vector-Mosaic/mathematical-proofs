import SPair
import QRGenus

/-!
# Preserving rank and finiteness of Sha on the same prime classes

Each prime admitted by the transfer comes with a new genus sum of
infinite order. Its two twists have ranks adding to one and finite
Tate–Shafarevich groups. The fixed factor determines the rank of the
new factor. Applying the argument in each order preserves the respective
local conditions and realizes both ranks.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Canonical Elliptic.Specialize Varying ComplexAdic
open scoped Classical WeierstrassCurve OrderTate

variable {B : ShortCurve} {D d : ℤ}

/-- Express finiteness as a predicate on the curve so that changes of
presentation carry along the topological instances of its coefficient module. -/
abbrev ShaFinite (E : ShortCurve) : Prop := Finite E.model.sha

/-- Retain the sign of the discriminant, its prescribed local square
classes, the exact rank and finiteness of Sha on a single class. -/
def AtRankFinite (B : ShortCurve) (M : ℕ) (d : ℤ) (j : Cardinal) : Prop :=
  ChebotarevClass fun p => p.Coprime M ∧ localClass M.primeFactors d.natAbs p ∧
    ∃ hp : p.Prime, (if 0 < d then B.primeTwist p hp else B.negPrimeTwist p hp).rank = j ∧
      ShaFinite (if 0 < d then B.primeTwist p hp else B.negPrimeTwist p hp)

theorem AtRankFinite.forget {M : ℕ} {j : Cardinal} (h : AtRankFinite B M d j) :
    AtRank B M d j := by
  apply h.mono
  rintro p _ ⟨hc,hl,hp,hr,_⟩
  exact ⟨hc,hl,hp,hr⟩

/-- At each transferred prime use the new class point to prove the
rank and finiteness conclusions together. -/
theorem replace_factor_finite (hnf : NewformInput embedding) (P : Parameter B (conductor B))
    (h : HeegnerPair (conductor B) D d) (Y : ClassPoint B D d)
    (hC : collection P.system B D d Y) (hy : addOrderOf Y.point = 0) (hd : (d : ℚ) ≠ 0)
    {M : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M) :
    AtRankFinite B M d (B.twist d hd).rank := by
  have hx : Parametrizes B P P.system := fun _ _ _ _ => by rw [P.system_eq]
  have bound := rank_bound (Descent.genus_bound P hx)
  have red := local_reduction (geometry_at P.specialize.cm.reduction).lifts
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast Y.qD.nonzero
  obtain ⟨ε,m,rfl⟩ := signed_index Y.qd.nonzero
  rw [SeedWindow.abs_mul] at hc
  have hsum := sum_eq_one bound h Y hC hy hD hd
  have ht := SeedWindow.from_seed hnf (conductor_ne B) hM h8 hN hc h Y hC hy (red _ _ h Y hC)
  unfold AtRankFinite
  rw [SeedWindow.abs_mul]
  apply ht.mono
  rintro p hp ⟨hp',hl,H,X,hX,hx'⟩
  refine ⟨hp',hl,hp,?_⟩
  have he : (((ε : ℤ) * p : ℤ) : ℚ) ≠ 0 := by exact_mod_cast X.qd.nonzero
  have hr := same_complement (sum_eq_one bound H X hX hx' hD he) hsum
  have hf : ShaFinite (B.twist ((ε : ℤ) * p : ℤ) he) :=
    (finite_collection P hx H X hX hx' hD he).2
  have hm : m ≠ 0 := by rintro rfl; simp at hd
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [ShortCurve.primeTwist, Nat.pos_of_ne_zero hm] using And.intro hr hf
  · simpa [ShortCurve.negPrimeTwist, not_lt_of_ge (Int.natCast_nonneg m)] using And.intro hr hf

/-- Either factor can be replaced by signed primes, with separate moduli
for the two transfers. -/
theorem class_ranks_finite (hnf : NewformInput embedding) (P : Parameter B (conductor B))
    (S : Sheet B D d) (hb : 2 < d.natAbs) (hy : addOrderOf (S.value P.system) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0)
    {M M' : ℕ} (hM : 0 < M) (h8 : 8 ∣ M)
    (hN : (conductor B).primeFactors ⊆ M.primeFactors) (hc : d.natAbs.Coprime M)
    (hM' : 0 < M') (h8' : 8 ∣ M')
    (hN' : (conductor B).primeFactors ⊆ M'.primeFactors) (hc' : D.natAbs.Coprime M') :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 ∧
      AtRankFinite B M d (B.twist d hd).rank ∧ AtRankFinite B M' D (B.twist D hD).rank := by
  have hx : Parametrizes B P P.system := fun _ _ _ _ => by rw [P.system_eq]
  let a := artin_at P.specialize.cm.split
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize P.system S R
  let Y := Z.toClass a
  have he : S.value P.system = Y.point := (S.value_eq R P.system).trans Z.h
  have hC : collection P.system B D d Y := ⟨S,R,Z,a,rfl⟩
  rw [he] at hy
  exact ⟨sum_eq_one (rank_bound (Descent.genus_bound P hx)) S.h Y hC hy hD hd,
    replace_factor_finite hnf P S.h Y hC hy hd hM h8 hN hc,
    replace_factor_finite hnf P (reverse_pair S.h hb) (mirror Y)
      (reversible P.system B D d S.h hb Y hC) hy hD hM' h8' hN' hc'⟩

/-- A positive proportion of rational primes admit a sign giving the
specified rank and finite Sha. -/
def SignedRankFinite (B : ShortCurve) (j : Cardinal) : Prop :=
  PrimeProportion fun p => ∃ hp : p.Prime,
    ((B.primeTwist p hp).rank = j ∧ ShaFinite (B.primeTwist p hp)) ∨
    ((B.negPrimeTwist p hp).rank = j ∧ ShaFinite (B.negPrimeTwist p hp))

theorem AtRankFinite.signed {M : ℕ} {j : Cardinal} (h : AtRankFinite B M d j) :
    SignedRankFinite B j := by
  apply h.proportion.mono
  rintro p _ ⟨_,_,hp,hr,hf⟩
  refine ⟨hp,?_⟩
  by_cases hd : 0 < d
  · rw [ite_eq_left hd] at hr hf
    exact .inl ⟨hr,hf⟩
  · rw [ite_eq_right hd] at hr hf
    exact .inr ⟨hr,hf⟩

/-- A single nontorsion genus sum gives positive proportions with
finite Sha at each of ranks zero and one. -/
theorem signed_finite_from_map (hnf : NewformInput embedding) (P : Parameter B (conductor B))
    (S : Sheet B D d) (hy : addOrderOf (S.value P.system) = 0) :
    SignedRankFinite B 0 ∧ SignedRankFinite B 1 := by
  have hb : 2 < d.natAbs := by have := S.h.modd.eq; have := S.h.other; omega
  have hM : 0 < 8 * conductor B := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (conductor_ne B))
  have hN := Nat.primeFactors_mono (dvd_mul_left (conductor B) 8) hM.ne'
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast S.h.fixed.ne_zero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast S.h.varying.ne_zero
  obtain ⟨hr,h₁,h₂⟩ := class_ranks_finite hnf P S hb hy hD hd hM
    (dvd_mul_right _ _) hN (pair_avoids (conductor_ne B) S.h) hM (dvd_mul_right _ _) hN
    (pair_avoids (conductor_ne B) (reverse_pair S.h hb))
  rcases alternatives hr with ⟨h₀,h₁'⟩ | ⟨h₁',h₀⟩
  · rw [h₀] at h₂
    rw [h₁'] at h₁
    exact ⟨h₂.signed,h₁.signed⟩
  · rw [h₀] at h₁
    rw [h₁'] at h₂
    exact ⟨h₁.signed,h₂.signed⟩

#print axioms AtRankFinite.forget
#print axioms replace_factor_finite
#print axioms class_ranks_finite
#print axioms AtRankFinite.signed
#print axioms signed_finite_from_map

end PrimeTwists.ShaProof
