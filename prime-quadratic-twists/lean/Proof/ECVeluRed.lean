import ECGoodModel
import ECVeluCoords
import ECAway
import ECSeparable

/-!
# Coordinates of a cyclic or noncyclic quotient after reduction

On torsion of order prime to p, a point outside the kernel stays outside.
Every term of the normalized Vélu sums can therefore be specialized.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

theorem sep_zero {K : Type} [Field K] [CharZero K] {W V : WeierstrassCurve K}
    [W.IsElliptic] [V.IsElliptic] (e : Isogeny W.toAffine V.toAffine) : Sep e := by
  refine ((isSeparable_comp_iff e.dual e).mp ?_).2
  rw [dual_comp]
  exact (isSeparable_mulByIntIsogeny_iff _ _).mpr (by exact_mod_cast e.degree_pos.ne')

namespace Good

variable {M N : Good s}

private def pair (s : Fibre B p) (a : Tate.K) (b : s.field) : Prop :=
  ∃ x : s.v.valuationSubring, (x : Tate.K) = a ∧ residue _ x = b

private theorem pair.sub {a a' : Tate.K} {b b' : s.field}
    (h : pair s a b) (k : pair s a' b') : pair s (a - a') (b - b') := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := k
  exact ⟨x-y, rfl, map_sub _ _ _⟩

private theorem pair.sum {I : Type} [Fintype I] {a : I → Tate.K} {b : I → s.field}
    (h : ∀ i, pair s (a i) (b i)) : pair s (∑ i, a i) (∑ i, b i) := by
  unfold pair at h
  choose f hf hg using h
  refine ⟨∑ i, f i, ?_, ?_⟩
  · change algebraMap s.v.valuationSubring Tate.K _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hf i
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hg i

private theorem coords {P : M.up} (ha : Away p P) :
    pair s P.xCoord (M.red P).xCoord ∧ pair s P.yCoord (M.red P).yCoord := by
  by_cases h : M.red P = 0
  · obtain rfl := reduce_zero s ha h
    rw [map_zero]
    exact ⟨⟨0,rfl,map_zero _⟩,⟨0,rfl,map_zero _⟩⟩
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := reduce_coords s P h
  exact ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩

variable (e : M.Iso N)

abbrev reducedKernel : AddSubgroup (M.bar⁄s.field).toAffine.Point :=
  (show AddSubgroup M.up from e.ker).map M.red

instance finite_reducedKernel : Finite (reducedKernel e) :=
  Set.finite_coe_iff.mpr (Set.Finite.image M.red (Set.finite_coe_iff.mp (show Finite e.ker from inferInstance)))

abbrev quotient := veluIsogeny M.W.toAffine e.ker
abbrev residual := veluIsogeny M.bar.toAffine (reducedKernel e)

theorem kernel_away (hc : p.Coprime e.degree) {P : M.up} (h : P ∈ e.ker) : Away p P := by
  have hs := sep_zero e
  refine ⟨e.degree,hc,?_⟩
  have he : e.toPointHom P = 0 := (e.mem_ker_iff_toPointHom_eq_zero P).mp h
  rw [← pointMap_dual_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom e, he, Hom.pointMap_zero]

def onKer (Q : e.ker) : reducedKernel e :=
  ⟨M.red Q.val, Q.val, Q.property, rfl⟩

def kerEquiv (hc : p.Coprime e.degree) : e.ker ≃ reducedKernel e :=
  Equiv.ofBijective (onKer e) (by
    constructor
    · intro P Q h
      exact Subtype.ext (reduce_injective s (W := M.W)
        (kernel_away e hc P.property) (kernel_away e hc Q.property) (congrArg Subtype.val h))
    · rintro ⟨T,U,hU,rfl⟩
      exact ⟨⟨U,hU⟩,rfl⟩)

theorem residual_degree (hc : p.Coprime e.degree) : (residual e).degree = e.degree := by
  have hs := sep_zero e
  rw [residual,degree_veluIsogeny,← Nat.card_congr (kerEquiv e hc),e.card_ker_eq_degree]

theorem mem_residual (hc : p.Coprime e.degree) {P : M.up} (ha : Away p P) :
    M.red P ∈ reducedKernel e ↔ P ∈ e.ker := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact (reduce_injective s (W := M.W) (kernel_away e hc hQ) ha h) ▸ hQ
  · exact fun h => ⟨P,h,rfl⟩

theorem specialize_quotient (hc : p.Coprime e.degree)
    (P : M.up) (ha : Away p P) (hne : P ∉ e.ker) :
    ∃ X Y : s.v.valuationSubring,
      (X : Tate.K) = ((quotient e).toPointHom P).xCoord ∧
      (Y : Tate.K) = ((quotient e).toPointHom P).yCoord ∧
      residue _ X = ((residual e).toPointHom (M.red P)).xCoord ∧
      residue _ Y = ((residual e).toPointHom (M.red P)).yCoord := by
  let _ := Fintype.ofFinite e.ker
  let _ := Fintype.ofFinite (reducedKernel e)
  obtain ⟨hX,hY⟩ := velu_coords (W := M.W) e.ker P hne
  obtain ⟨hX',hY'⟩ := velu_coords (W := M.bar) (reducedKernel e) (M.red P)
    ((mem_residual e hc ha).not.mpr hne)
  rw [← Equiv.sum_comp (kerEquiv e hc)] at hX' hY'
  have hs (Q : e.ker) := kernel_away e hc Q.property
  have hx (Q : e.ker) := (coords (ha.add (hs Q))).1.sub (coords (hs Q)).1
  have hy (Q : e.ker) := (coords (ha.add (hs Q))).2.sub (coords (hs Q)).2
  obtain ⟨x,hx₁,hx₂⟩ := pair.sum hx
  obtain ⟨y,hy₁,hy₂⟩ := pair.sum hy
  refine ⟨x,y,hx₁.trans hX.symm,hy₁.trans hY.symm,
    hx₂.trans (Eq.trans ?_ hX'.symm),hy₂.trans (Eq.trans ?_ hY'.symm)⟩
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun Z : M.down => Z.xCoord - (M.red i.val).xCoord) (map_add M.red P i.val)
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun Z : M.down => Z.yCoord - (M.red i.val).yCoord) (map_add M.red P i.val)

end Good

end PrimeTwists.Elliptic.Specialize
