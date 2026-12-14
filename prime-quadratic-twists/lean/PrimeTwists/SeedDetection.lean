module

public import PrimeTwists.Fibre
public import PrimeTwists.TateEnd
public import PrimeTwists.TateDegree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FinitePoint

@[expose] public section

/-!
# From infinite order to a detecting inert prime

The arithmetic input of Lombardo and Tronto concerns the relative degrees
of division fields. The finite-quotient Kummer argument, Chebotarev, the
choice of a place, specialization and transfer from the rational twist to
the original genus point are separate deductions.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve

/-- The two-power instance of Lombardo and Tronto, Theorem 1.1.
The endomorphism condition is included to make its verification explicit. -/
def DivisionInput : Prop :=
  ∀ (C : ShortCurve),
    Function.Bijective (Int.castRingHom
      (TauCeti.Isogeny.Hom C.model.toAffine C.model.toAffine)) →
    ∀ (P : C.model.toAffine.Point), addOrderOf P = 0 → Tate.LombardoTronto C.model P

/-- The detecting class controls the rational reduction at every good
place compatible with the chosen arithmetic Frobenius. -/
theorem rational_detection (hLT : DivisionInput)
    (C : ShortCurve) (P : C.model.toAffine.Point) (hP : addOrderOf P = 0)
    (χ : GQ →* ℤˣ) (hχ : Continuous χ) (hcχ : χ (Tate.conjugation Tate.embedding) = -1)
    (u : ℕ) :
    ChebotarevClass fun p => χ (frob p) = -1 ∧
      ∀ [_h : Fact p.Prime], Nonempty (Fibre C p) ∧
        ∀ t : Fibre C p, 2 ^ (u+1) ∣ addOrderOf (t.rational P) := by
  let A := (Tate.tower C.model P).action
  have hb := Tate.boundedIndex C.model P (hLT C (Tate.endomorphisms C.model) P hP)
  obtain ⟨j,g,hg⟩ := A.detector χ (Tate.conjugation_squared Tate.embedding) hcχ
    (Tate.determinant C.model P Tate.embedding) hb u
  let F := A.finiteAction χ j (2^u)
  have ho := A.open_kernel χ hχ (Tate.continuous_ρ C.model) (Tate.continuous_z C.model P) j (2^u)
  obtain ⟨M, hM, hgood⟩ := Fibre.away C
  apply OnClass.arithmetic
  refine ⟨M, hM, F.ker, inferInstance, ho, Subgroup.finiteIndex_ker F, g, ?_⟩
  rintro p hp hcop ⟨a, ha⟩
  have he := MonoidHom.mem_ker.mp ha
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv] at he
  obtain ⟨hi, hno⟩ := hg (frob p) (isConj_iff.mpr ⟨F a, he⟩)
  refine ⟨hi, fun [_] => ⟨hgood p hcop, fun t => ?_⟩⟩
  obtain ⟨s⟩ := t.specializes P j
  exact s.order u hno

abbrev cc := Tate.conjugation Tate.embedding

/-- The translating class need not be determined. For two elements
outside the quadratic kernel the two images differ by at most sign. -/
theorem conjugate_sign {d e : ℤ} (qD : QuadraticAction d) (qd : QuadraticAction e)
    {B : ShortCurve} {Y : Tate.Points B.model}
    (hY : ∀ g : GQ, qD.χ g = qd.χ g →
      Tate.act B.model g Y = (qd.χ g : ℤ) • Y)
    {c σ : GQ} (hc : (qD.χ * qd.χ) c = -1) (hσ : (qD.χ * qd.χ) σ = -1) :
    Tate.act B.model c Y = Tate.act B.model σ Y ∨
      Tate.act B.model c Y = -Tate.act B.model σ Y := by
  have h : (qD.χ * qd.χ) (σ⁻¹ * c) = 1 := by rw [map_mul, map_inv, hc, hσ, inv_mul_cancel]
  have h' : qD.χ (σ⁻¹ * c) = qd.χ (σ⁻¹ * c) := by
    rw [MonoidHom.mul_apply, ← eq_inv_iff_mul_eq_one] at h
    rw [h]
    rcases Int.units_eq_one_or (qd.χ (σ⁻¹ * c)) with hq | hq <;> simp [hq]
  have he := congrArg (Tate.act B.model σ) (hY _ h')
  rw [← Tate.act_mul, mul_inv_cancel_left, map_zsmul] at he
  rcases Int.units_eq_one_or (qd.χ (σ⁻¹ * c)) with hq | hq
  · exact Or.inl (by simpa [hq] using he)
  · exact Or.inr (by simpa [hq] using he)


/-- Further finite exclusions are allowed when choosing the detecting class. -/
theorem ChebotarevClass.excluding {P : ℕ → Prop} (h : ChebotarevClass P)
    {m : ℕ} (hm : m ≠ 0) : ChebotarevClass fun p => p.Coprime m ∧ P p := by
  obtain ⟨F, g, S, hh⟩ := h
  refine ⟨F, g, m.primeFactors ∪ S, ?_⟩
  intro p hp hin hout
  rw [Finset.mem_union, not_or] at hout
  exact ⟨hp.coprime_iff_not_dvd.mpr fun hdiv =>
    hout.1 (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hm⟩), hh p hp hin hout.2⟩

variable {B : ShortCurve} {d e : ℤ}
    (qD : QuadraticAction d) (qd : QuadraticAction e)
    (Y : Tate.Points B.model)

def Detects (B : ShortCurve) (Y : Tate.Points B.model)
    (χ : GQ →* ℤˣ) (u p : ℕ) : Prop :=
  χ (frob p) = -1 ∧ ∃ (_hp : Fact p.Prime) (s : Fibre B p),
    u < (addOrderOf (s.red Y)).factorization 2

/-- Either rational twist supplied by descent gives the required order
at the original genus point. This uses only one of the two combinations. -/
theorem detects_of_twist (hLT : DivisionInput)
    (hχ : (qD.χ * qd.χ) cc = -1)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g →
      Tate.act B.model g Y = (qd.χ g : ℤ) • Y)
    {a : ℤ} (ha : (a : ℚ) ≠ 0) (q : QuadraticAction a)
    (P : (B.twist a ha).model.toAffine.Point) (hP : addOrderOf P = 0)
    (hdesc : Tate.twistEquiv B ha q (Tate.rational _ P) = Y + Tate.act B.model cc Y ∨
             Tate.twistEquiv B ha q (Tate.rational _ P) = Y - Tate.act B.model cc Y)
    (u : ℕ) :
    ChebotarevClass (Detects B Y (qD.χ * qd.χ) u) := by
  have h := rational_detection hLT (B.twist a ha) P hP (qD.χ * qd.χ)
    (qD.mul qd).continuous hχ u
  obtain ⟨M, hM, hgood⟩ := Fibre.away B
  obtain ⟨m, hm, htwist⟩ := Fibre.twist_away B ha q
  apply ((h.excluding hM).excluding hm).mono
  rintro p hp ⟨ht,hc,hi,hdet⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s⟩ := hgood p hc
  obtain ⟨t, ht'⟩ := htwist p ht s
  have hdiv := hdet.2 t
  rw [← ht' P] at hdiv
  have hpos := s.positive_order (s.mem_source (Tate.genus_fixed_sq B qD qd Y hY _))
  refine ⟨hi, inferInstance, s, ?_⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp
  apply hdiv.trans
  have hz : s.red (Tate.act B.model cc Y) = s.F (s.red Y) ∨
      s.red (Tate.act B.model cc Y) = -s.F (s.red Y) := by
    rw [s.equivariant]
    rcases conjugate_sign qD qd hY hχ hi with h | h
    · exact Or.inl (congrArg s.red h)
    · exact Or.inr (by rw [h, map_neg])
  exact Kummer.combination_order_dvd (AddMonoidHom.id _) Function.injective_id
    s.F.toAddMonoidHom hz
    (hdesc.imp (fun h => by simp only [h, AddMonoidHom.id_apply, map_add])
      (fun h => by simp only [h, AddMonoidHom.id_apply, map_sub]))

/-- There is a single class of inert primes with the desired precision,
without any disjointness assumption on torsion and quadratic fields. -/
theorem seed_detection (hLT : DivisionInput)
    (hd : d * e < 0)
    (hY : ∀ g : GQ, qD.χ g = qd.χ g →
      Tate.act B.model g Y = (qd.χ g : ℤ) • Y)
    (hn : addOrderOf Y = 0) (u : ℕ) :
    ChebotarevClass (Detects B Y (qD.χ * qd.χ) u) := by
  have hc := qD.mul_at_conj_neg qd (Tate.conjugation_apply Tate.embedding) hd
  have hD := Int.cast_ne_zero (α := ℚ) |>.mpr qD.nonzero
  have he := Int.cast_ne_zero (α := ℚ) |>.mpr qd.nonzero
  rcases Tate.biquadratic_descent B hD he qD qd Y cc hc hY hn with
    ⟨P,hP,h⟩ | ⟨P,hP,h⟩
  · exact detects_of_twist qD qd Y hLT hc hY hD qD P hP h u
  · exact detects_of_twist qD qd Y hLT hc hY he qd P hP h u

#print axioms rational_detection
#print axioms conjugate_sign
#print axioms detects_of_twist
#print axioms seed_detection
end PrimeTwists
