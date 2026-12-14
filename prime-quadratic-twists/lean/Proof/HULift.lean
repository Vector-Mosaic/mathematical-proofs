import HList
import HUCurve
import HUPoint
import HUAdd

/-!
# Simultaneous lift of a marked curve and a list of cyclic directions

Exact positive order and distinct directions are finite tests in the
point group. After lifting the points independently, reindex the whole
tuple at once to make these tests hold at every index.
-/

noncomputable section
namespace PrimeTwists.Hecke.Eval
open Filter WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {L : Eval} {W : ℕ → WeierstrassCurve Tate.K} {V : WeierstrassCurve ℂ}
  {T : ∀ i, (W i).toAffine.Point} {Z : V.toAffine.Point} {p n : ℕ}

/-- Retain the same index wherever the chosen tuple is already valid. -/
theorem Rel.reindex (h : L.Rel T Z) {σ : ℕ → ℕ} (he : σ =ᶠ[Ω] id) :
    L.Rel (W := fun i => W (σ i)) (fun i => T (σ i)) Z := by
  refine ⟨(L.curve_congr (he.fun_comp W)).trans h.1, h.2.1.trans ?_, ?_, ?_⟩
  · exact ⟨he.symm.rw (fun _ i => T i = 0), he.rw (fun _ i => T i = 0)⟩
  · exact ((L.eq _ _).mpr (he.fun_comp (fun i => (T i).xCoord))).trans h.2.2.1
  · exact ((L.eq _ _).mpr (he.fun_comp (fun i => (T i).yCoord))).trans h.2.2.2

private theorem order_test {A : Type} [AddMonoid A] (x : A) (hn : n ≠ 0) :
    addOrderOf x = n ↔ n • x = 0 ∧ ∀ r : Fin n, 0 < r.val → r.val • x ≠ 0 := by
  rw [addOrderOf_eq_iff (Nat.pos_of_ne_zero hn)]
  exact and_congr_right fun _ => ⟨fun h r => h r r.isLt, fun h r hr => h ⟨r, hr⟩⟩

variable [∀ i, (W i).IsElliptic] [V.IsElliptic]

theorem Rel.order (h : L.Rel T Z) (hn : n ≠ 0) :
    addOrderOf Z = n ↔ ∀ᶠ i in Ω, addOrderOf (T i) = n := by
  simp only [order_test _ hn, eventually_and, eventually_all]
  refine and_congr (h.nsmul n).2.1 (forall_congr' fun r => imp_congr_right fun _ => ?_)
  exact (not_congr (h.nsmul r.val).2.1).trans Ultrafilter.eventually_not.symm

variable [Fact p.Prime]

theorem directions {u : Fin (p+1) → V.toAffine.Point}
    {v : ∀ i, Fin (p+1) → (W i).toAffine.Point}
    (h : ∀ j, L.Rel (fun i => v i j) (u j)) :
    Directions p u ↔ ∀ᶠ i in Ω, Directions p (v i) := by
  simp only [Directions, eventually_and, eventually_all]
  refine and_congr (forall_congr' fun j => (h j).order (Fact.out : p.Prime).ne_zero)
    (forall_congr' fun j => forall_congr' fun k =>
      imp_congr_right fun _ => forall_congr' fun r => ?_)
  exact (not_congr ((h j).eq ((h k).nsmul r.val))).trans Ultrafilter.eventually_not.symm

/-- A simultaneous lift with the prescribed order and directions everywhere. -/
theorem lift_list (L : Eval) {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (V : WeierstrassCurve ℂ) [V.IsElliptic] (Z : V.toAffine.Point)
    (hZ : addOrderOf Z = n) (u : Fin (p+1) → V.toAffine.Point) (hu : Directions p u) :
    ∃ W : ℕ → WeierstrassCurve Tate.K, ∃ _h : ∀ i, (W i).IsElliptic,
      ∃ T : ∀ i, (W i).toAffine.Point, ∃ v : ∀ i, Fin (p+1) → (W i).toAffine.Point,
        L.curve W = V ∧ L.Rel T Z ∧ (∀ i, addOrderOf (T i) = n) ∧
        (∀ j, L.Rel (fun i => v i j) (u j)) ∧ (∀ i, Directions p (v i)) := by
  obtain ⟨W, hW, hV⟩ := L.curve_lift V
  obtain ⟨T, hT⟩ := L.rel_lift hV Z
  choose v hv using fun j => L.rel_lift hV (u j)
  let good (i : ℕ) := addOrderOf (T i) = n ∧ Directions p (fun j => v j i)
  have hg : ∀ᶠ i in Ω, good i :=
    ((hT.order hn).mp hZ).and ((directions (v := fun i j => v j i) hv).mp hu)
  obtain ⟨i₀, h₀⟩ := hg.exists
  let σ (i : ℕ) := if good i then i else i₀
  have he : σ =ᶠ[Ω] id := hg.mono fun _ hi => ite_eq_left hi
  have hs : ∀ i, good (σ i) := by
    intro i
    unfold σ
    split
    · assumption
    · exact h₀
  exact ⟨fun i => W (σ i), fun i => hW (σ i), fun i => T (σ i), fun i j => v j (σ i),
    (hT.reindex he).1, hT.reindex he, fun i => (hs i).1, fun j => (hv j).reindex he,
    fun i => (hs i).2⟩

#print axioms Rel.reindex
#print axioms Rel.order
#print axioms directions
#print axioms lift_list

end PrimeTwists.Hecke.Eval
