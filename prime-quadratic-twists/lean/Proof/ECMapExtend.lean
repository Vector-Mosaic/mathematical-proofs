import ECPrimeMap
import ECDegreeShift

/-!
# Recovering every degree by varying the isogeny

The prime-to-characteristic torsion separates homomorphisms. If one map
between the two curves has degree prime to p, translate by multiples of it
to get a second such map. Subtraction gives the reduction. Comparing three
translations also gives the full degree, even in the inseparable case.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

namespace Good

variable {M N : Good s}
variable {T : Good s} {f g : M.Map N} {r u : M.Small N}

theorem Agrees.unique (hr : Agrees f r) (hu : Agrees f u) : r = u := by
  apply Hom.eq_of_infinite_setOf_pointMap_eq
  apply (away_infinite M.bar s.two_ne s.odd).mono
  intro P hP
  obtain ⟨Q,hQ,rfl⟩ := lift_away (M := M) P hP
  exact (hr Q hQ).trans (hu Q hQ).symm

theorem Agrees.add (hr : Agrees f r) (hu : Agrees g u) : Agrees (f + g) (r + u) := by
  intro P hP
  rw [Hom.add_pointMap,Hom.add_pointMap,hr P hP,hu P hP,map_add]

theorem Agrees.sub (hr : Agrees f r) (hu : Agrees g u) : Agrees (f - g) (r - u) := by
  intro P hP
  rw [Hom.sub_pointMap,Hom.sub_pointMap,hr P hP,hu P hP,map_sub]

theorem Agrees.smul (hr : Agrees f r) (n : ℕ) : Agrees (n • f) (n • r) := by
  intro P hP
  rw [Hom.nsmul_pointMap, Hom.nsmul_pointMap, hr P hP, map_nsmul]

theorem Agrees.comp {w : N.Map T} {v : N.Small T} (hv : Agrees w v) (hr : Agrees f r) :
    Agrees (w.comp f) (v.comp r) := by
  intro P hP
  obtain ⟨n,hn,h⟩ := hP
  have ha : Away p (f.pointMap P) := ⟨n,hn,by rw [← Hom.pointMap_nsmul, h, Hom.pointMap_zero]⟩
  rw [Hom.comp_pointMap, Hom.comp_pointMap, hr P ⟨n,hn,h⟩, hv _ ha]

theorem nonzero_of_coprime (hc : p.Coprime f.degree) : f ≠ 0 := by
  intro h
  rw [h, Hom.degree_zero, Nat.coprime_zero_right] at hc
  exact (Fact.out : p.Prime).ne_one hc

theorem agree_prime (hc : p.Coprime f.degree) :
    ∃ r : M.Small N, Agrees f r ∧ f.degree = r.degree := by
  obtain ⟨e,he⟩ := (Hom.eq_zero_or_exists_ofIsogeny f).resolve_left (nonzero_of_coprime hc)
  subst f
  rw [Hom.degree_ofIsogeny] at hc
  obtain ⟨e',_,hd,hr,_⟩ := prime_map e hc
  exact ⟨Hom.ofIsogeny e',hr,by rw [Hom.degree_ofIsogeny,Hom.degree_ofIsogeny,hd]⟩

theorem agrees (hp : 3 < p) (f g : M.Map N) (hc : p.Coprime g.degree) :
    ∃ r : M.Small N, Agrees f r ∧ f.degree = r.degree := by
  obtain ⟨u,hu,_⟩ := agree_prime hc
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := exists_coprime_shifts hp f g hc
  obtain ⟨r',hr',_⟩ := agree_prime hi
  let r := r' - i • u
  have hr : Agrees f r := by
    simpa only [add_sub_cancel_right] using hr'.sub (hu.smul i)
  have he (n : ℕ) (hn : p.Coprime (f + n • g).degree) :
      (f + n • g).degree = (r + n • u).degree := by
    obtain ⟨v,hv,hd⟩ := agree_prime hn
    rw [hd,hv.unique (hr.add (hu.smul n))]
  exact ⟨r,hr,degree_eq_of_three_shifts f g r u hij hjk (he _ hi) (he _ hj) (he _ hk)⟩

#print axioms agrees
end Good

end PrimeTwists.Elliptic.Specialize
