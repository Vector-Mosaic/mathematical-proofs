import ECAway

/-!
# Exact-order pairs as a locally closed locus over the integers

The last two coordinates encode the marked point. At level one these
are both zero by the convention for the identity. At each higher level
we require an affine solution, killed by the indicated integer and by
no smaller positive integer. This is a condition on geometric points
in every characteristic, including characteristics dividing the level.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open WeierstrassCurve WeierstrassCurve.Affine

abbrev Poly := MvPolynomial (Fin 7) ℤ
def coords {K : Type} [CommRing K] (W : WeierstrassCurve K) (x y : K) : Fin 7 → K :=
  ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, x, y]
def tuple {K : Type} [Field K] (W : WeierstrassCurve K) (T : W.toAffine.Point) : Fin 7 → K :=
  coords W T.xCoord T.yCoord

private def X : Fin 7 → Poly := MvPolynomial.X
private def U : WeierstrassCurve Poly := ⟨X 0, X 1, X 2, X 3, X 4⟩

private def eqn : Poly :=
  X 6 ^ 2 + X 0 * X 5 * X 6 + X 2 * X 6 -
    (X 5 ^ 3 + X 1 * X 5 ^ 2 + X 3 * X 5 + X 4)

private def kill (m : ℕ) : Poly := (U.ΨSq m).eval (X 5)

variable {K : Type} [Field K]

private theorem unpack (z : Fin 7 → K) :
    ∃ W : WeierstrassCurve K, ∃ x y, z = coords W x y := by
  refine ⟨⟨z 0, z 1, z 2, z 3, z 4⟩, z 5, z 6, ?_⟩
  funext i
  fin_cases i <;> rfl

private def ev (W : WeierstrassCurve K) (x y : K) : Poly →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) (coords W x y)

private theorem ev_X (W : WeierstrassCurve K) (x y : K) (i : Fin 7) :
    ev W x y (X i) = coords W x y i :=
  MvPolynomial.eval₂_X _ _ _

private theorem ev_curve (W : WeierstrassCurve K) (x y : K) :
    U.map (ev W x y) = W := by
  ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, U, ev_X] <;> rfl

private theorem ev_delta (W : WeierstrassCurve K) (x y : K) :
    ev W x y U.Δ ≠ 0 ↔ W.IsElliptic := by
  rw [← map_Δ, ev_curve, isElliptic_iff, isUnit_iff_ne_zero]

private theorem ev_eqn (W : WeierstrassCurve K) (x y : K) :
    ev W x y eqn = 0 ↔ W.toAffine.Equation x y := by
  rw [equation_iff']
  simp only [eqn, map_sub, map_add, map_mul, map_pow, ev_X]
  rfl

variable [DecidableEq K] {W : WeierstrassCurve K} {x y : K}

private theorem ev_kill (h : W.toAffine.Nonsingular x y) (m : ℕ) :
    ev W x y (kill m) = 0 ↔ m • Point.some x y h = 0 := by
  rw [kill, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map,
    ← map_ΨSq, ev_curve, ev_X]
  exact (W.eval_ΨSq_eq_zero_iff_zsmul_eq_zero h (m : ℤ)).trans
    zsmul_fromAffine_eq_zero_iff

private theorem ev_order (h : W.toAffine.Nonsingular x y) (n : ℕ) [NeZero n] :
    ev W x y (kill n) = 0 ∧ ev W x y (∏ m ∈ Finset.Ioo 0 n, kill m) ≠ 0 ↔
      addOrderOf (Point.some x y h) = n := by
  rw [ev_kill h, map_prod, Finset.prod_ne_zero_iff, addOrderOf_eq_iff (NeZero.pos n)]
  refine and_congr_right fun _ => ⟨fun ha m hm hp e => ?_, fun ha m hm e => ?_⟩
  · exact ha m (Finset.mem_Ioo.mpr ⟨hp,hm⟩) ((ev_kill h m).mpr e)
  · obtain ⟨hp, hlt⟩ := Finset.mem_Ioo.mp hm
    exact ha m hlt hp ((ev_kill h m).mp e)

/-- Two equations and a single inequation encode the curve and the
point of prescribed exact order, uniformly in the field. -/
theorem pair_locus (n : ℕ) [NeZero n] :
    ∃ (S : Set Poly) (d : Poly), ∀ (K : Type) [Field K] [DecidableEq K] (z : Fin 7 → K),
      ((∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom K) z f = 0) ∧
        MvPolynomial.eval₂ (Int.castRingHom K) z d ≠ 0) ↔
      ∃ (W : WeierstrassCurve K) (_ : W.IsElliptic) (T : W.toAffine.Point),
        addOrderOf T = n ∧ z = tuple W T := by
  by_cases hn : n = 1
  · subst n
    refine ⟨{X 5, X 6}, U.Δ, ?_⟩
    intro K _ _ z
    simp only [Set.forall_mem_insert, Set.forall_mem_singleton]
    constructor
    · obtain ⟨W,x,y,rfl⟩ := unpack z
      change (ev W x y (X 5) = 0 ∧ ev W x y (X 6) = 0) ∧ ev W x y U.Δ ≠ 0 → _
      rw [ev_delta, ev_X, ev_X]
      change (x = 0 ∧ y = 0) ∧ W.IsElliptic → _
      rintro ⟨⟨rfl,rfl⟩,hell⟩
      exact ⟨W,hell,0,addOrderOf_zero,rfl⟩
    · rintro ⟨W,hell,T,ht,rfl⟩
      have hT := (addOrderOf_eq_iff (show 0 < (1 : ℕ) by decide)).mp ht
      obtain rfl : T = 0 := by simpa only [one_smul] using hT.1
      change (ev W 0 0 (X 5) = 0 ∧ ev W 0 0 (X 6) = 0) ∧ ev W 0 0 U.Δ ≠ 0
      rw [ev_X, ev_X, ev_delta]
      exact ⟨⟨rfl,rfl⟩,hell⟩
  refine ⟨{eqn, kill n}, U.Δ * ∏ m ∈ Finset.Ioo 0 n, kill m, ?_⟩
  intro K _ _ z
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton]
  constructor
  · obtain ⟨W,x,y,rfl⟩ := unpack z
    change (ev W x y eqn = 0 ∧ ev W x y (kill n) = 0) ∧
      ev W x y (U.Δ * ∏ m ∈ Finset.Ioo 0 n, kill m) ≠ 0 → _
    rw [ev_eqn, map_mul, mul_ne_zero_iff, ev_delta]
    rintro ⟨⟨h,hk⟩,hell,hsmall⟩
    have hns : W.toAffine.Nonsingular x y := equation_iff_nonsingular.mp h
    exact ⟨W,hell,Point.some x y hns,(ev_order hns n).mp ⟨hk,hsmall⟩,rfl⟩
  · rintro ⟨W,hell,T,ht,rfl⟩
    have hT : T ≠ 0 := fun h => hn (ht.symm.trans (by rw [h, addOrderOf_zero]))
    have hns := Point.nonsingular_coords hT
    have ho := (ev_order hns n).mpr (by rw [Point.some_coords hT, ht])
    change (ev W T.xCoord T.yCoord eqn = 0 ∧ ev W T.xCoord T.yCoord (kill n) = 0) ∧
      ev W T.xCoord T.yCoord (U.Δ * ∏ m ∈ Finset.Ioo 0 n, kill m) ≠ 0
    rw [ev_eqn, map_mul, mul_ne_zero_iff, ev_delta]
    exact ⟨⟨hns.left,ho.1⟩,hell,ho.2⟩

#print axioms pair_locus

end PrimeTwists.Elliptic.Specialize
