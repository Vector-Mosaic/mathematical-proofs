import KDQuotNormalize
import KDQuotMarks

/-!
# Good quotient with prescribed special fibre

Choose the first and third coefficients by lifting Frobenius on the
source. Three lifted two-torsion points recover the remaining coefficients
integrally and identify the entire reduced equation.
-/

noncomputable section
namespace PrimeTwists.Descent.Quotient

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {q : ℕ} [Fact q.Prime] {s : Fibre B q}

private theorem special (M : Good s) (d : s.v.valuationSubring) (hd : 2*d = 1)
    (U : Fin 3 → M.up) (hn : ∀ i, M.red (U i) ≠ 0) (ht : ∀ i, U i + U i = 0)
    (hi : Function.Injective (fun i ↦ (M.red (U i)).xCoord))
    (x : Fin 3 → s.v.valuationSubring)
    (hx : ∀ i, residue _ (x i) = (M.red (U i)).xCoord ^ q) :
    let D := integralModel s.v.valuationSubring M.W
    (model d (D.a₁^q) (D.a₃^q) x).map (residue _) = M.bar.map (frobenius s.field q) := by
  intro D
  let r := residue s.v.valuationSubring
  let F := frobenius s.field q
  let y := fun i ↦ (M.red (U i)).xCoord
  have hd' : 2 * r d = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg r hd
  have hf : F (r d) = r d := by
    apply mul_left_cancel₀ s.two_ne
    rw [hd', ← map_ofNat F 2, ← map_mul, hd', map_one]
  have hM : M.bar = model (r d) M.bar.a₁ M.bar.a₃ y := by
    apply model_eq M.bar _ _ _ hd' rfl rfl y hi
    exact fun i ↦ ⟨M.red (U i), hn i, by rw [← map_add, ht, map_zero], rfl⟩
  refine Eq.trans ?_ (congrArg (fun A : WeierstrassCurve s.field ↦ A.map F) hM.symm)
  change (model d (D.a₁^q) (D.a₃^q) x).map r =
    (model (r d) (r D.a₁) (r D.a₃) y).map F
  rw [model_map, model_map, hf, map_pow, map_pow, show r ∘ x = F ∘ y from funext hx]
  rfl

private theorem integral (M : Good s) (d : s.v.valuationSubring) (hd : 2*d = 1)
    (U : Fin 3 → M.up) (hn : ∀ i, M.red (U i) ≠ 0) (ht : ∀ i, U i + U i = 0)
    (hi : Function.Injective (fun i ↦ (M.red (U i)).xCoord))
    (a b : s.v.valuationSubring) (W : WeierstrassCurve Tate.K) [W.IsElliptic]
    (h₁ : W.a₁ = a) (h₃ : W.a₃ = b) (g : M.up →+ W.toAffine.Point)
    (hg : ∀ P, M.red P ≠ 0 → g P ≠ 0 ∧
      ∃ x : s.v.valuationSubring, (x : Tate.K) = (g P).xCoord ∧
        residue _ x = (M.red P).xCoord ^ q) :
    ∃ x : Fin 3 → s.v.valuationSubring, W = (model d a b x)⁄Tate.K ∧
      ∀ i, residue _ (x i) = (M.red (U i)).xCoord ^ q := by
  choose x hx hr using fun i ↦ (hg (U i) (hn i)).2
  let ι := algebraMap s.v.valuationSubring Tate.K
  have hi' : Function.Injective (ι ∘ x) := by
    intro i j he
    have h : x i = x j := IsFractionRing.injective s.v.valuationSubring Tate.K he
    apply hi
    apply (frobenius s.field q).injective
    change (M.red (U i)).xCoord ^ q = (M.red (U j)).xCoord ^ q
    rw [← hr, ← hr, h]
  refine ⟨x, ?_, hr⟩
  change W = (model d a b x).map ι
  rw [model_map]
  have hd' : 2 * ι d = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg ι hd
  apply model_eq W _ _ _ hd' h₁ h₃ (ι ∘ x) hi'
  exact fun i ↦ ⟨g (U i), (hg _ (hn i)).1, by rw [← map_add, ht, map_zero], (hx i).symm⟩

private theorem reduce_abscissa (N : Good s) (P : N.up) (hp : P ≠ 0)
    (x : s.v.valuationSubring) (hx : (x : Tate.K) = P.xCoord) :
    N.red P ≠ 0 ∧ (N.red P).xCoord = residue _ x := by
  have hn : N.red P ≠ 0 := by
    rw [Good.red, Ne, Point.reductionHom_eq_zero_iff]
    exact not_or.mpr ⟨hp, by rw [← hx]; exact (show s.v (x : Tate.K) ≤ 1 from x.property).not_gt⟩
  obtain ⟨y, _, hy, _, ky, _⟩ := reduce_coords s (W := N.W) P hn
  have he : y = x := Subtype.ext (hy.trans hx.symm)
  exact ⟨hn, ky.symm.trans (congrArg (residue _) he)⟩

theorem good (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = q)
    (hk : ∀ T, φ.toPointHom T = 0 → M.red T = 0) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine),
      e.degree = 1 ∧ N.bar = M.bar.map (frobenius s.field q) ∧
      ∀ P, M.red P ≠ 0 →
      let Q := N.red (e.toPointHom (φ.toPointHom P))
      Q ≠ 0 ∧ Q.xCoord = (M.red P).xCoord ^ q := by
  obtain ⟨U, hn, ht, hi⟩ := marks M
  obtain ⟨d, hd'⟩ := half s
  let D := integralModel s.v.valuationSubring M.W
  obtain ⟨W, hw, e, h₁, h₃, he, hg⟩ :=
    normalized M φ hd hk (U 0) (hn 0) (D.a₁^q : s.v.valuationSubring) (D.a₃^q : s.v.valuationSubring)
  let g := e.toPointHom.comp φ.toPointHom
  obtain ⟨x, hW, hx⟩ := integral M d hd' U hn ht hi (D.a₁^q) (D.a₃^q) W h₁ h₃ g hg
  let L := model d (D.a₁^q) (D.a₃^q) x
  have hL : L.map (residue _) = M.bar.map (frobenius s.field q) :=
    special M d hd' U hn ht hi x hx
  have hI : W.IsIntegral s.v.valuationSubring := ⟨⟨L, hW⟩⟩
  have hl : integralModel s.v.valuationSubring W = L :=
    WeierstrassCurve.map_injective (IsFractionRing.injective s.v.valuationSubring Tate.K)
      ((baseChange_integralModel_eq _ _).trans hW)
  have hs : (integralModel s.v.valuationSubring W).IsElliptic := by
    rw [hl, isElliptic_iff, ← residue_ne_zero_iff_isUnit, ← map_Δ, hL]
    exact (M.bar.map (frobenius s.field q)).isUnit_Δ.ne_zero
  let N : Good s := { W := W }
  have hN : N.bar = M.bar.map (frobenius s.field q) :=
    (congrArg (fun A : WeierstrassCurve s.v.valuationSubring ↦ A.map (residue _)) hl).trans hL
  refine ⟨N, e, he, hN, ?_⟩
  intro P hp
  obtain ⟨hz, t, ht', hr⟩ := hg P hp
  obtain ⟨hn', hx'⟩ := reduce_abscissa N (g P) hz t ht'
  exact ⟨hn', hx'.trans hr⟩

end PrimeTwists.Descent.Quotient
