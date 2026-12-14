import XRelation
import XMap
import ECParamAlgebraic

/-!
# Specialization of the level-eleven coordinates

A marked point of order eleven retains its order at 103. This makes the
denominators of the normalized gaps and of the final ordinate units. Lift
the coordinates of the point before multiplication by five, so that the
last step is a group homomorphism even if its output is the origin.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] (s : Fibre E p)

/-- The given good fibre has the stated short equation over the residue field. -/
theorem toSmall_eq : base s.field = s.C⁄s.field := by
  let D : WeierstrassCurve s.v.valuationSubring := ⟨0,0,0,-432,8208⟩
  have he : integralModel s.v.valuationSubring (E.model⁄Tate.K) = D := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective _ Tate.K)
    refine (baseChange_integralModel_eq _ _).trans ?_
    apply WeierstrassCurve.ext <;> simp only [WeierstrassCurve.baseChange, D, E, ShortCurve.model,
      map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_ofNat, map_neg, map_zero]
  refine Eq.trans ?_ s.eqn
  rw [he]
  apply WeierstrassCurve.ext <;> simp only [base, D,
    map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_ofNat, map_neg, map_zero]

def toSmall : (base s.field).toAffine.Point →+ s.points :=
  (AddEquiv.cast (M := fun C : WeierstrassCurve s.field => C.toAffine.Point)
    (toSmall_eq s)).toAddMonoidHom

theorem toSmall_injective : Function.Injective (toSmall s) :=
  (AddEquiv.cast (M := fun C : WeierstrassCurve s.field => C.toAffine.Point)
    (toSmall_eq s)).injective

private abbrev upstairs : s.v.valuationSubring →+* ℂ :=
  Tate.embedding.comp (algebraMap _ Tate.K)

private def Linked (a : ℂ) (b : s.field) : Prop :=
  ∃ x : s.v.valuationSubring, upstairs s x = a ∧ residue _ x = b

variable {s}

private theorem Linked.sub {a c : ℂ} {b d : s.field} (h : Linked s a b) (g : Linked s c d) :
    Linked s (a-c) (b-d) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x-y, map_sub _ _ _, map_sub _ _ _⟩

private theorem Linked.div {a c : ℂ} {b d : s.field} (h : Linked s a b) (g : Linked s c d)
    (hd : d ≠ 0) : Linked s (a/c) (b/d) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  have hu := (residue_ne_zero_iff_isUnit y).mp hd
  let z := x * (↑(hu.unit⁻¹) : s.v.valuationSubring)
  have he : z * y = x := by unfold z; rw [mul_assoc, hu.val_inv_mul, mul_one]
  exact ⟨z, (eq_div_iff (hu.map (upstairs s)).ne_zero).mpr (by rw [← map_mul, he]),
    (eq_div_iff hd).mpr (by rw [← map_mul, he])⟩

private theorem linked_multiple (M : Good s) (T : M.up)
    (ht : addOrderOf (M.red T) = 11) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) :
    Linked s (j • T.mapAlong Tate.embedding Tate.embedding.injective).xCoord
      (j • M.red T).xCoord := by
  have hn : M.red (j • T) ≠ 0 := by rw [map_nsmul]; exact nsmul_ne _ ht hj hj'
  obtain ⟨x,_,hx,_,hr,_⟩ := reduce_coords s (W := M.W) _ hn
  refine ⟨x, ?_, ?_⟩
  · change Tate.embedding (x : Tate.K) = _
    rw [hx, ← Point.xCoord_mapAlong Tate.embedding Tate.embedding.injective,
      ← Nat.cast_smul_eq_nsmul ℤ, Point.mapAlong_zsmul, natCast_zsmul]
  · rw [← map_nsmul]
    exact hr

private theorem linked_gap (M : Good s) (T : M.up) (ht : addOrderOf (M.red T) = 11)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) :
    Linked s (gap (T.mapAlong Tate.embedding Tate.embedding.injective) j)
      (gap (M.red T) j) := by
  have h₁ := linked_multiple M T ht (j := 1) (by decide) (by decide)
  rw [one_smul, one_smul] at h₁
  have h₂ := linked_multiple M T ht (j := 2) (by decide) (by decide)
  exact ((linked_multiple M T ht hj hj').sub h₁).div (h₂.sub h₁) (gap_denom_ne _ ht)

private theorem linked_xy {a b : ℂ} {a' b' : s.field}
    (ha : Linked s a a') (hb : Linked s b b') (hv : valid a' b') :
    Linked s (x11 a b) (x11 a' b') ∧ Linked s (y11 a b) (y11 a' b') := by
  obtain ⟨x,rfl,rfl⟩ := ha
  obtain ⟨y,rfl,rfl⟩ := hb
  have hden : Linked s (1 - upstairs s y) (1 - residue _ y) :=
    ⟨1-y, by simp, by simp⟩
  have hnum : Linked s (2*(upstairs s y)^2*upstairs s x-1+3*upstairs s y-4*(upstairs s y)^2)
      (2*(residue _ y)^2*residue _ x-1+3*residue _ y-4*(residue _ y)^2) :=
    ⟨2*y^2*x-1+3*y-4*y^2,
      by simp only [map_mul, map_pow, map_ofNat, map_sub, map_add, map_one],
      by simp only [map_mul, map_pow, map_ofNat, map_sub, map_add, map_one]⟩
  obtain ⟨z,hz,hz'⟩ := hnum.div hden (sub_ne_zero.mpr hv.2.2.2.1.symm)
  exact ⟨⟨36*(1-y)-12,
      by simp only [x11, map_mul, map_sub, map_one, map_ofNat],
      by simp only [x11, map_mul, map_sub, map_one, map_ofNat]⟩,
    ⟨108*z, by rw [map_mul, map_ofNat, hz]; rfl, by rw [map_mul, map_ofNat, hz']; rfl⟩⟩

private theorem lift_reduces {x y : ℂ} {x' y' : s.field}
    (hx : Linked s x x') (hy : Linked s y y')
    (R : (E.model⁄ℂ).toAffine.Point) (S : s.points)
    (hr : Represents R ![x,y,1]) (hs : Represents S ![x',y',1]) :
    ∃ P : Tate.Points E.model, embed E P = R ∧ s.red P = S := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  let z : Fin 3 → s.v.valuationSubring := ![a,b,1]
  have hu : Tate.embedding ∘ (algebraMap s.v.valuationSubring Tate.K ∘ z) =
      ![upstairs s a, upstairs s b, 1] := by
    funext i
    fin_cases i <;> simp [z, upstairs]
  have hd : residue _ ∘ z = ![residue _ a, residue _ b, 1] := by
    funext i
    fin_cases i <;> simp [z]
  rw [← hu] at hr
  obtain ⟨P,hP⟩ := embed_value _ _ hr
  refine ⟨P,hP,?_⟩
  have hn : residue _ ∘ z ≠ 0 := fun h => by simpa [z] using congrFun h 2
  rw [← hd] at hs
  apply Represents.unique _ hs
  apply specializes_projective s _ _ hn
  apply (embed_iff _ _).mp
  rwa [hP]

private theorem paint_rep {K : Type} [Field K] [(base K).IsElliptic] {a b : K}
    (hv : valid a b) : Represents (paint a b) ![x11 a b, y11 a b, 1] := by
  rw [paint_eq hv]
  simp

private theorem complex_order {W : WeierstrassCurve Tate.K} (T : W.toAffine.Point)
    (h : addOrderOf T = 11) :
    addOrderOf (T.mapAlong Tate.embedding Tate.embedding.injective) = 11 := by
  let u : W.toAffine.Point →+ (W.map Tate.embedding).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong Tate.embedding Tate.embedding.injective)
      (Point.mapAlong_add Tate.embedding Tate.embedding.injective)
  exact (addOrderOf_injective u
    (Point.mapAlong_injective Tate.embedding Tate.embedding.injective) T).trans h

/-- Specialization through an explicit short model, with no exceptional
place beyond good reduction and invertibility of the marking order. -/
theorem value_red_of_coprime (P : Parameter E 11) (e : base ℂ = E.model⁄ℂ)
    (hp : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      P.value W T = AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point) e (out T))
    (s : Fibre E p) (hc : p.Coprime 11) (M : Good s) (T : M.up) (ht : addOrderOf T = 11) :
    s.red (P.overQbar M.W T) = toSmall s (out (M.red T)) := by
  have hu : Away p T := ⟨11, hc, by rw [← ht, addOrderOf_nsmul_eq_zero]⟩
  have ht' : addOrderOf (M.red T) = 11 := (reduce_order s (W := M.W) hu).trans ht
  have ha := linked_gap M T ht' (j := 3) (by decide) (by decide)
  have hb := linked_gap M T ht' (j := 4) (by decide) (by decide)
  have hv := valid_mark s.two_ne ht'
  have hv' := valid_mark (by norm_num : (2 : ℂ) ≠ 0) (complex_order T ht)
  have : (base ℂ).IsElliptic := by rw [e]; infer_instance
  have : (base s.field).IsElliptic := by rw [toSmall_eq s]; infer_instance
  obtain ⟨hx,hy⟩ := linked_xy ha hb hv
  obtain ⟨R,hR,hR'⟩ := lift_reduces hx hy _ _ ((paint_rep hv').cast e)
    ((paint_rep hv).cast (toSmall_eq s))
  have he : P.overQbar M.W T = 5 • R := by
    apply embed_injective E
    rw [P.overQbar_embed _ _ ht, hp, out, map_nsmul, map_nsmul, hR]
  rw [he, map_nsmul, hR', out, map_nsmul]
  rfl

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

/-- In particular the level-eleven formula specializes at 103. -/
theorem value_red (P : Parameter E 11) (e : base ℂ = E.model⁄ℂ)
    (hp : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point),
      P.value W T = AddEquiv.cast (M := fun A : WeierstrassCurve ℂ => A.toAffine.Point) e (out T))
    (s : Fibre E 103) (M : Good s) (T : M.up)
    (ht : addOrderOf T = 11) :
    s.red (P.overQbar M.W T) = toSmall s (out (M.red T)) :=
  value_red_of_coprime P e hp s (by decide) M T ht

theorem param11_red (s : Fibre E 103) (M : Good s) (T : M.up)
    (ht : addOrderOf T = 11) :
    s.red (param11.overQbar M.W T) = toSmall s (out (M.red T)) :=
  value_red param11 (base_eq ℂ) param11_value s M T ht

#print axioms toSmall_injective
#print axioms param11_red

end PrimeTwists.Marked11
