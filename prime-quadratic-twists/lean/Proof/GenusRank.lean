import PrimeTwists.TwistDescent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The two rational twists in one genus eigenspace

The two rational point groups map to the genus eigenspace by addition
after untwisting. At complex conjugation their signs differ, so every
point common to both images is killed by two. Rank-nullity over the integers
therefore bounds the sum of ranks without assuming torsion-freeness.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

/-- The common character on the subgroup fixing the product of the roots. -/
def eigenspace (B : ShortCurve) {D d : ℤ} (qD : QuadraticAction D) (qd : QuadraticAction d) :
    Submodule ℤ (Tate.Points B.model) where
  carrier := {P | ∀ g : GQ, qD.χ g = qd.χ g →
    Tate.act B.model g P = (qD.χ g : ℤ) • P}
  zero_mem' := by intro g _; rw [map_zero, smul_zero]
  add_mem' := by
    intro P Q hP hQ g hg
    rw [map_add, hP g hg, hQ g hg, zsmul_add]
  smul_mem' := by
    intro a P hP g hg
    rw [map_zsmul, hP g hg, smul_comm]

variable (B : ShortCurve) {D d : ℤ}

private def untwist (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d) :
    (B.twist d hd).model.toAffine.Point →ₗ[ℤ] Tate.Points B.model :=
  ((Tate.twistEquiv B hd q).toAddMonoidHom.comp (Tate.rational _)).toIntLinearMap

private theorem untwist_injective (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d) :
    Function.Injective (untwist B hd q) :=
  (Tate.twistEquiv B hd q).injective.comp (Tate.rational_injective _)

private theorem act_untwist (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d) (g : GQ)
    (P : (B.twist d hd).model.toAffine.Point) :
    Tate.act B.model g (untwist B hd q P) = (q.χ g : ℤ) • untwist B hd q P := by
  have h := Tate.twistEquiv_act B hd q g (Tate.rational _ P)
  rw [Tate.act_rational] at h
  have he : untwist B hd q P = (q.χ g : ℤ) • Tate.act B.model g (untwist B hd q P) := h
  conv_rhs => rw [he]
  rcases Int.units_eq_one_or (q.χ g) with hs | hs <;> simp [hs]

private theorem opposite_signs {A : Type} [AddCommGroup A] {x : A} {a b : ℤˣ}
    (hs : a * b = -1) (he : (a : ℤ) • x = (b : ℤ) • x) : (2 : ℤ) • x = 0 := by
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  rcases Int.units_eq_one_or a with ha | ha
  · have hb : b = -1 := by simpa [ha] using hs
    simpa [ha,hb] using he
  · have hb : b = 1 := by simpa [ha] using hs
    simpa [ha,hb] using he.symm

private theorem rank_sup {A : Type} [AddCommGroup A] (P Q : Submodule ℤ A)
    (h : ∀ x, x ∈ P → x ∈ Q → (2 : ℤ) • x = 0) :
    Module.rank ℤ ↥(P ⊔ Q) = Module.rank ℤ P + Module.rank ℤ Q := by
  have hi : Module.rank ℤ ↥(P ⊓ Q) = 0 :=
    rank_eq_zero_iff.mpr fun x => ⟨2, by decide, Subtype.ext (h x.val x.property.1 x.property.2)⟩
  rw [← Submodule.rank_sup_add_rank_inf_eq P Q, hi, add_zero]

private abbrev twistImage (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d) :=
  LinearMap.range (untwist B hd q)

private theorem twistImage_iff (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d)
    (P : Tate.Points B.model) :
    P ∈ twistImage B hd q ↔ ∀ g : GQ, Tate.act B.model g P = (q.χ g : ℤ) • P := by
  constructor
  · rintro ⟨x,rfl⟩ g
    exact act_untwist B hd q g x
  · intro h
    obtain ⟨x,hx,_⟩ := Tate.twist_descent B hd q P h
    exact ⟨x,hx⟩

private theorem rank_twistImage (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d) :
    Module.rank ℤ (twistImage B hd q) = (B.twist d hd).rank :=
  rank_range_of_injective _ (untwist_injective B hd q)

variable (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) (hneg : D*d < 0)
    (qD : QuadraticAction D) (qd : QuadraticAction d)

private theorem images_le :
    twistImage B hD qD ⊔ twistImage B hd qd ≤ eigenspace B qD qd := by
  apply sup_le
  · intro P hP g _
    exact (twistImage_iff B hD qD P).mp hP g
  · intro P hP g hg
    rw [hg]
    exact (twistImage_iff B hd qd P).mp hP g

include hneg in
private theorem images_rank :
    Module.rank ℤ ↥(twistImage B hD qD ⊔ twistImage B hd qd) =
      (B.twist D hD).rank + (B.twist d hd).rank := by
  rw [← rank_twistImage B hD qD, ← rank_twistImage B hd qd]
  apply rank_sup
  intro P hP hQ
  let c := Tate.conjugation Tate.embedding
  have hc : qD.χ c * qd.χ c = -1 :=
    qD.mul_at_conj_neg qd (Tate.conjugation_apply Tate.embedding) hneg
  exact opposite_signs hc (((twistImage_iff B hD qD P).mp hP c).symm.trans
    ((twistImage_iff B hd qd P).mp hQ c))

/-- The rank of a submodule containing all doubles is the full rank.
This uses the fact that the kernel of doubling itself has rank zero. -/
private theorem rank_of_doubles {A : Type} [AddCommGroup A] {P Q : Submodule ℤ A}
    (hPQ : P ≤ Q) (hQP : ∀ x, x ∈ Q → (2 : ℤ) • x ∈ P) :
    Module.rank ℤ P = Module.rank ℤ Q := by
  let f : Q →ₗ[ℤ] A := (2 : ℤ) • Q.subtype
  have hr : LinearMap.range f ≤ P := by
    rintro _ ⟨x,rfl⟩
    exact hQP x.val x.property
  have hk : Module.rank ℤ (LinearMap.ker f) = 0 := by
    apply rank_eq_zero_iff.mpr
    intro x
    refine ⟨2, by decide, Subtype.ext (Subtype.ext ?_)⟩
    exact LinearMap.mem_ker.mp x.property
  apply (Submodule.rank_mono hPQ).antisymm
  rw [← f.rank_range_add_rank_ker, hk, add_zero]
  exact Submodule.rank_mono hr

include hneg in
private theorem doubles_in_images (P : Tate.Points B.model) (hP : P ∈ eigenspace B qD qd) :
    (2 : ℤ) • P ∈ twistImage B hD qD ⊔ twistImage B hd qd := by
  let c := Tate.conjugation Tate.embedding
  have hc : qD.χ c * qd.χ c = -1 :=
    qD.mul_at_conj_neg qd (Tate.conjugation_apply Tate.embedding) hneg
  have he : ∀ g : GQ, qD.χ g = qd.χ g → Tate.act B.model g P = (qd.χ g : ℤ) • P := by
    intro g hg
    rw [← hg]
    exact hP g hg
  have hadd : (P - Tate.act B.model c P) + (P + Tate.act B.model c P) = (2 : ℤ) • P := by
    rw [add_comm P (Tate.act B.model c P), ← add_assoc, sub_add_cancel]
    exact (two_smul ℤ P).symm
  rcases Tate.biquadratic_eigen B qD qd P c hc he with ⟨_,_,hp,hm⟩ | ⟨_,_,hp,hm⟩
  · exact Submodule.mem_sup.mpr ⟨_, (twistImage_iff B hD qD _).mpr hm,
      _, (twistImage_iff B hd qd _).mpr hp, hadd⟩
  · exact Submodule.mem_sup.mpr ⟨_, (twistImage_iff B hD qD _).mpr hp,
      _, (twistImage_iff B hd qd _).mpr hm, (add_comm _ _).trans hadd⟩

include hneg in
/-- The genus rank equals the sum of the rational twist ranks, including
when the point groups have torsion or their ranks are infinite. -/
theorem rank_pair_eq : (B.twist D hD).rank + (B.twist d hd).rank =
    Module.rank ℤ (eigenspace B qD qd) :=
  (images_rank B hD hd hneg qD qd).symm.trans
    (rank_of_doubles (images_le B hD hd qD qd) (doubles_in_images B hD hd hneg qD qd))

include hneg in
/-- Both rational twists contribute to the same integral genus eigenspace. -/
theorem rank_pair (h : Module.rank ℤ (eigenspace B qD qd) ≤ 1) :
    (B.twist D hD).rank + (B.twist d hd).rank ≤ 1 := by
  rw [rank_pair_eq B hD hd hneg qD qd]
  exact h

#print axioms eigenspace
#print axioms rank_pair_eq
#print axioms rank_pair
end PrimeTwists.Varying
