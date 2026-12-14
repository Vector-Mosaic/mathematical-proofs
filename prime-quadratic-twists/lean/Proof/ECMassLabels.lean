import ECMassBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Twelve Legendre markings

Order two distinct nonzero points of order two and choose a square root
of the difference of their abscissas. The change of variables records
both the first abscissa and the signed scale. Thus all twelve maps
remain distinct even when several labels have the same parameter.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny WeierstrassCurve
open scoped Classical WeierstrassCurve

private abbrev Ordered := {a : Fin 3 × Fin 3 // a.1 ≠ a.2}
private abbrev Marks := Ordered × Bool

private theorem marks_card : Fintype.card Marks = 12 := by decide

variable {K : Type} [Field K] [IsAlgClosed K]

private theorem three_points (V : WeierstrassCurve K) [V.IsElliptic] (h2 : (2 : K) ≠ 0) :
    ∃ x y : Fin 3 → K, Function.Injective x ∧ ∀ i,
      V.toAffine.Equation (x i) (y i) ∧ V.ψ₂.evalEval (x i) (y i) = 0 := by
  let P := V.twoTorsionPolynomial
  have ha : P.a ≠ 0 := by
    change (4 : K) ≠ 0
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hs : (P.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  have hc := Cubic.card_roots_of_discr_ne_zero ha hs
    (V.twoTorsionPolynomial_discr_ne_zero_of_isElliptic h2.isUnit)
  rw [Cubic.map_roots, Polynomial.map_id] at hc
  let e := (Finset.equivFinOfCardEq hc).symm
  let x : Fin 3 → K := fun i => (e i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hy (i : Fin 3) : ∃ y : K, V.toAffine.Equation (x i) y ∧ V.ψ₂.evalEval (x i) y = 0 := by
    have hroot : P.toPoly.IsRoot (x i) :=
      (Polynomial.mem_roots (Cubic.ne_zero_of_a_ne_zero ha)).mp
        (Multiset.mem_toFinset.mp (e i).property)
    obtain ⟨y,h,he⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff
      (W := V.toAffine) ⟨h2⟩ V.isUnit_Δ.ne_zero (x i)).mp hroot
    exact ⟨y,h.1,(Affine.Point.some_add_self_eq_zero_iff h).mp he⟩
  choose y hy using hy
  exact ⟨x,y,hx,hy⟩

private theorem scales (h2 : (2 : K) ≠ 0) (d : K) (hd : d ≠ 0) :
    ∃ u : Bool → Kˣ, Function.Injective u ∧ ∀ b, (u b : K)^2 = d := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
  have hr0 : r ≠ 0 := fun h => hd (by rw [← hr, h, zero_pow (by decide : 2 ≠ 0)])
  let a := Units.mk0 r hr0
  have hne : a ≠ -a := by
    intro he
    have he' : r = -r := congrArg Units.val he
    exact mul_ne_zero h2 hr0 (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he')
  refine ⟨fun b => if b then a else -a, ?_, ?_⟩
  · intro b c h
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte, Ne.symm hne]
  · intro b
    cases b <;> simp [a, hr]

private theorem markings (V : WeierstrassCurve K) [V.IsElliptic] (h2 : (2 : K) ≠ 0) :
    ∃ C : Marks → VariableChange K, Function.Injective C ∧ ∀ m, ∃ t, C m • V = Leg t := by
  obtain ⟨x,y,hx,hy⟩ := three_points V h2
  choose u hu hu2 using fun a : Ordered =>
    scales h2 (x a.val.2 - x a.val.1) (sub_ne_zero.mpr (hx.ne a.property.symm))
  let C (m : Marks) := V.toLegendre h2.isUnit (u m.1 m.2) (x m.1.val.1) (y m.1.val.1)
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨a',b'⟩ he
    have hscale : u a b = u a' b' := congrArg VariableChange.u he
    have hfirst : x a.val.1 = x a'.val.1 := congrArg VariableChange.r he
    have hsecond : x a.val.2 = x a'.val.2 := by
      calc
        _ = (u a b : K)^2 + x a.val.1 := by rw [hu2, sub_add_cancel]
        _ = _ := by rw [hscale, hfirst, hu2, sub_add_cancel]
    have ha : a = a' := Subtype.ext (Prod.ext (hx hfirst) (hx hsecond))
    subst a'
    exact Prod.ext rfl (hu a hscale)
  · rintro ⟨a,b⟩
    have h : ∃ d, C (a,b) • V = freyCurve 1 d :=
      ⟨_, toLegendre_smul h2.isUnit (u a b) (hy a.val.1).1 (hy a.val.2).1
        (hy a.val.1).2 (hy a.val.2).2 (hu2 a b).symm⟩
    obtain ⟨d,hd⟩ := h
    exact ⟨-d, by rw [Leg, neg_neg, hd]⟩

variable {p : ℕ} {V : WeierstrassCurve K}

private def markedMap (t : Targets K p) (C : VariableChange K) (h : C • V = Leg t.val) :
    AtDegree V p 1 :=
  ⟨t, variableChangeIsogeny C h, degree_variableChangeIsogeny C h⟩

private def records (e : AtDegree V p 1) (C : VariableChange K) : Prop :=
  ∃ h : C • V = Leg e.1.val, variableChangeIsogeny C h = e.2.val

omit [IsAlgClosed K] in
private theorem recorded_unique {e : AtDegree V p 1} {C C' : VariableChange K}
    (h : records e C) (h' : records e C') : C = C' := by
  obtain ⟨hc,he⟩ := h
  obtain ⟨hc',he'⟩ := h'
  exact (variableChangeIsogeny_inj C C' hc hc').mp (he.trans he'.symm)

omit [IsAlgClosed K] in
private theorem markedMap_inj {t t' : Targets K p} {C C' : VariableChange K}
    {h : C • V = Leg t.val} {h' : C' • V = Leg t'.val}
    (he : markedMap t C h = markedMap t' C' h') : C = C' := by
  have hr : records (markedMap t C h) C := ⟨h,rfl⟩
  rw [he] at hr
  exact recorded_unique hr ⟨h',rfl⟩

theorem twelve [Fact p.Prime] [CharP K p] (hp : 3 < p)
    (V : WeierstrassCurve K) [V.IsElliptic] (hs : V.IsSupersingular p) :
    Nonempty (Fin 12 ↪ AtDegree V p 1) := by
  have h2 : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := K) (n := 2)]
    exact fun h => (not_le.mpr (by omega : 2 < p))
      (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff K p 2).mp h))
  obtain ⟨C,hC,ht⟩ := markings V h2
  choose t ht using ht
  let target (m : Marks) : Targets K p := ⟨t m, by
    rw [← ht m]
    exact ⟨inferInstance, (isSupersingular_variableChange_iff (C m)).mpr hs⟩⟩
  let f : Marks ↪ AtDegree V p 1 :=
    ⟨fun m => markedMap (target m) (C m) (ht m), fun _ _ he => hC (markedMap_inj he)⟩
  exact ⟨(Fintype.equivFinOfCardEq marks_card).symm.toEmbedding.trans f⟩

#print axioms twelve
end PrimeTwists.Elliptic.Mass
