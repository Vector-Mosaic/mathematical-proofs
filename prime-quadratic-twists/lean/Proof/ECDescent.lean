import ECTorsionIdeal
import ECSeparable
import ECInertSS

/-!
# Strict descent of a CM-linear isogeny

A prime-order kernel point supplies an ideal I with nonunit norm.
The inclusion for I has prime-to-characteristic degree and kernel
contained in the given kernel. Factoring shrinks the degree, with a
possibly different ideal class as source.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

variable {ρ : 𝓞 F.K →+* K} {D : Family K F ρ}

theorem Intertwines.descend {U : WeierstrassCurve K} [U.IsElliptic]
    {a : 𝓞 F.K →+* Endo W} {b : 𝓞 F.K →+* Endo V} {c : 𝓞 F.K →+* Endo U}
    {φ : Isogeny W.toAffine V.toAffine} {d : Isogeny W.toAffine U.toAffine}
    {e : Isogeny U.toAffine V.toAffine} (h : Intertwines (F := F) a b φ)
    (hd : Intertwines (F := F) a c d) (he : e.comp d = φ) :
    Intertwines (F := F) c b e := by
  subst φ
  intro z
  rw [← sub_eq_zero]
  apply (Hom.comp_eq_zero_iff.mp (show
    ((b z).comp (Hom.ofIsogeny e) - (Hom.ofIsogeny e).comp (c z)).comp (Hom.ofIsogeny d)
      = 0 from ?_)).resolve_right (Hom.ofIsogeny_ne_zero d)
  rw [Hom.sub_comp,Hom.comp_assoc,Hom.ofIsogeny_comp_ofIsogeny,h z,
    Hom.comp_assoc,hd z,← Hom.comp_assoc,Hom.ofIsogeny_comp_ofIsogeny,sub_self]

variable [IsAlgClosed K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem Family.smaller (D : Family K F ρ) (hc : 0 < F.c) (hd : Squarefree (1 - 4*F.c))
    (i : F.Pic) (ss : (D.W i).IsSupersingular p) (a : 𝓞 F.K →+* Endo V)
    (φ : Isogeny (D.W i).toAffine V.toAffine) (hs : Sep φ)
    (hi : Intertwines (F := F) (D.action i) a φ) (hn : φ.degree ≠ 1) :
    ∃ (j : F.Pic) (e : Isogeny (D.W j).toAffine V.toAffine),
      Sep e ∧ Intertwines (F := F) (D.action j) a e ∧ e.degree < φ.degree := by
  obtain ⟨r,hr,T,hT,hφ⟩ := ker_prime φ hs hn
  let _ : Fact r.Prime := ⟨hr⟩
  have hne : r ≠ p := hT ▸ prime_ne_char ss T
  have hco := (Nat.coprime_primes hp.out hr).mpr hne.symm
  have hrk : (r : K) ≠ 0 := fun hz =>
    hp.out.coprime_iff_not_dvd.mp hco ((CharP.cast_eq_zero_iff K p _).mp hz)
  have hθ : (Hom.ofIsogeny φ).pointMap ((D.action i F.theta).pointMap T) = 0 := by
    rw [← Hom.comp_pointMap,← hi F.theta,Hom.comp_pointMap,hφ,Hom.pointMap_zero]
  obtain ⟨I,hI,hker⟩ := ideal_step (D.action i) hc hd hrk (Hom.ofIsogeny φ) T hT hφ hθ
  let j := (ClassGroup.mk0 I)⁻¹ * i
  obtain ⟨d,hdg,hdi,hm⟩ := D.inclusion I j i (by simp [j])
  have hdc : p.Coprime d.degree := by
    rw [hdg]
    rcases hI with hI|hI
    · rwa [hI]
    rw [hI]
    exact hco.pow_right _
  have hk (U : (D.W i).toAffine.Point) (hu : (Hom.ofIsogeny d).pointMap U = 0) :
      (Hom.ofIsogeny φ).pointMap U = 0 := by
    apply hker U
    intro z hz
    by_cases h₀ : z = 0
    · rw [h₀,map_zero,Hom.zero_pointMap]
    obtain ⟨u,he⟩ := hm z hz h₀
    rw [he, ← Hom.ofIsogeny_comp_ofIsogeny,Hom.comp_pointMap,hu,Hom.pointMap_zero]
  obtain ⟨e,he,hse⟩ := sep_factor φ d hs (sep_degree d hdc) hk
  refine ⟨j,e,hse,hi.descend hdi he,?_⟩
  have hgt : 1 < d.degree := by
    rw [hdg]
    rcases hI with hI|hI
    · rw [hI]; exact hr.one_lt
    rw [hI]; exact one_lt_pow₀ hr.one_lt (by decide)
  rw [← he,degree_comp]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero e.degree_ne_zero) hgt

#print axioms Family.smaller
end PrimeTwists.Elliptic
