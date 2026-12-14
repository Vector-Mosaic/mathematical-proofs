import ECReductions
import ECUnimodular
import ECCompose

/-!
# Level structure for the split specialization

Choose the cyclic subgroup for one quotient character on each CM curve.
The inclusion isogenies intertwine the actions and preserve the order of
its generators, so they carry these generators to unit multiples.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

theorem unit_multiple {G : Type} [AddCommGroup G] {n : ℕ} [NeZero n] {T U : G}
    (ht : addOrderOf T = n) (hu : addOrderOf U = n) (hm : ∃ z : ℤ, U = z • T) :
    ∃ k : ℕ, k.Coprime n ∧ U = k • T := by
  have hf : IsOfFinAddOrder T := addOrderOf_ne_zero_iff.mp (ht.symm ▸ NeZero.ne n)
  obtain ⟨z,hz⟩ := hm
  have hmem : U ∈ AddSubgroup.zmultiples T := ⟨z,hz.symm⟩
  obtain ⟨k,hk⟩ := hf.mem_multiples_iff_mem_zmultiples.mpr hmem
  refine ⟨k, ?_, hk.symm⟩
  have heq : addOrderOf (k • T) = n := (congrArg addOrderOf hk).trans hu
  rw [hf.addOrderOf_nsmul T k, ht, Nat.div_eq_self] at heq
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  exact heq.resolve_left (NeZero.ne n)

theorem level_split {B : ShortCurve} {p n : ℕ} [hp : Fact p.Prime] {s : Fibre B p}
    {F : Domain} {ρ : 𝓞 F.K →+* s.field} {D : Family s.field F ρ}
    {v : Values n s} {Y : Packet n F → s.points} [NeZero n]
    (hn : (n : s.field) ≠ 0) (hs : SplitField n F) (hv : Evaluates D v Y)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod n) :
    Nonempty (AtSplit v F ρ (fun i => Y (q,i))) := by
  have hc : p.Coprime n := hp.out.coprime_iff_not_dvd.mpr fun hd =>
    hn ((CharP.cast_eq_zero_iff s.field p n).mpr hd)
  choose T ht hl _ using fun i => unique_line (D.action i) hs hn q
  refine ⟨{ W := D.W, T := T, ht := ht, action := D.action,
            mult := fun i z => DFunLike.congr_fun (D.type i) z,
            point := fun i => hv i q (T i) (ht i) (hl i),
            inclusion := ?_ }⟩
  intro P hP i j hj
  obtain ⟨μ, hμ, hmap, hfac⟩ := D.inclusion P i j hj
  have hd : μ.degree = p := hμ.trans hP
  refine ⟨μ, hd, ?_, hfac⟩
  have hu := preserved_order μ (by rw [hd]; exact hc) (T j) (ht j)
  exact unit_multiple (ht i) hu
    (line_multiples (D.action i) hs hn q _ _ hu (ht i) (hmap.maps (hl j)) (hl i))

end PrimeTwists.Elliptic

#print axioms PrimeTwists.Elliptic.level_split
