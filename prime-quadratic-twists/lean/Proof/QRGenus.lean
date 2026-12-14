import QRFamily
import QRPart
import QROne
import KDSigns

/-!
# The genus rank bound from two auxiliary primes

For either surviving projection the first rows give rank zero on the
opposite twist. The grid on the chosen twist gives rank one at the
rational point obtained by descent. The same argument with the two
factors exchanged covers the other projection of the original sum.
-/

noncomputable section
namespace PrimeTwists.Descent

open Canonical Varying Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

private theorem forget_grid {Y : Tate.Points B.model} {χ : GQ →* ℤˣ}
    (h : TwoRows B Y χ) : Rows B Y χ := by
  obtain ⟨H,hH,ho,hχ,N,hN⟩ := h
  refine ⟨H,hH,ho,hχ,N,?_⟩
  intro p hp _ hi s
  obtain ⟨δ,hδ,α,hα,_⟩ := hN p hp hi s
  exact ⟨δ,hδ,α,hα⟩

private theorem rank_sum_of_part (Y : ClassPoint B D d) (h : D*d < 0)
    (hr : TwoRows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf (part Y) = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 := by
  have hz := (ranks_of_part Y h (forget_grid hr) hy hD hd).1
  obtain ⟨R,hR,ho⟩ := Tate.twist_descent B hd Y.qd (part Y) (part_eigen Y h)
  have hc : (Y.qD.mul Y.qd).χ cc = -1 :=
    Y.qD.mul_at_conj_neg Y.qd (Tate.conjugation_apply Tate.embedding) h
  rw [hz, zero_add]
  apply two_layers_rank_one _ _ hc R (ho.trans hy)
  rw [← (Tate.twistEquiv B hd Y.qd).symm_apply_eq.mpr hR.symm]
  exact two_layers_of_part Y h hd hr

private theorem rank_sum_of_rows (Y : ClassPoint B D d) (h : D*d < 0)
    (hr : TwoRows B Y.point (Y.qD.mul Y.qd).χ) (hy : addOrderOf Y.point = 0)
    (hD : (D : ℚ) ≠ 0) (hd : (d : ℚ) ≠ 0) :
    (B.twist D hD).rank + (B.twist d hd).rank = 1 := by
  rcases either_part Y h hy with hp | hp
  · exact rank_sum_of_part Y h hr hp hD hd
  have hm : TwoRows B (mirror Y).point ((mirror Y).qD.mul (mirror Y).qd).χ := by
    rw [mirror_point, mirror_qD, mirror_qd, QuadraticAction.mul_χ, mul_comm]
    rwa [QuadraticAction.mul_χ] at hr
  rw [add_comm]
  exact rank_sum_of_part (mirror Y) (by rwa [mul_comm]) hm hp hd hD

/-- A nontorsion sheet value bounds the integral genus eigenspace for
every choice of the two quadratic actions. -/
theorem genus_bound (P : Parameter B (conductor B)) {X : Images}
    (hx : Parametrizes B P X) : GenusBound B X := by
  intro D d S hy qD qd
  have h : D*d < 0 := S.h.imag.trans (by decide)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast qD.nonzero
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast qd.nonzero
  rw [← rank_pair_eq B hD hd h qD qd]
  obtain ⟨R,_⟩ := choose_reps B S.F 1 one_ne_zero
  obtain ⟨Z⟩ := realize X S R
  let a := artin_at (specialization P hx).cm.split
  let Y := Z.toClass a
  have he : S.value X = Y.point := (S.value_eq R X).trans Z.h
  have hr := two_sheet_rows P hx S (Y.qD.mul Y.qd)
  rw [he] at hy hr
  exact (rank_sum_of_rows Y h hr hy hD hd).le

#print axioms genus_bound
end PrimeTwists.Descent
