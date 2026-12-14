import ECParamSpecialization

/-!
# Reality of the principal CM invariant

The chosen representative in the principal class can be any integral
principal ideal. Scale its period lattice to the image of the full order,
where complex conjugation permutes the two absolutely convergent lattice
sums defining the Weierstrass invariants.
-/

noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize Complex TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve ComplexConjugate

variable {F : Domain}

/-- Conjugation takes a generator of the quadratic order to a root of
its defining quadratic, and hence preserves the embedded order. -/
private theorem conj_order (f : 𝓞 F.K →+* ℂ) (a : 𝓞 F.K) :
    ∃ b : 𝓞 F.K, f b = conj (f a) := by
  obtain ⟨t, ht⟩ : ∃ b : 𝓞 F.K, f b = conj (f F.theta) := by
    have h := quadratic_action (F := F) f
    have hc := congrArg (conj : ℂ →+* ℂ) h
    rw [map_mul, map_sub, map_intCast] at hc
    have he : (f F.theta - conj (f F.theta)) * (f F.theta + conj (f F.theta) - 1) = 0 := by
      linear_combination h - hc
    rcases mul_eq_zero.mp he with h₁ | h₂
    · exact ⟨F.theta, sub_eq_zero.mp h₁⟩
    · refine ⟨1 - F.theta, ?_⟩
      rw [map_sub, map_one]
      linear_combination -h₂
  obtain ⟨x, rfl⟩ := F.order.symm.surjective a
  refine ⟨x.re • (1 : 𝓞 F.K) + x.im • t, ?_⟩
  conv_rhs => rw [← x.re_smul_add_im_smul]
  simp only [map_add, map_zsmul, map_one, ht, Domain.theta]

private theorem conj_G (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
    (n : ℕ) : conj (L.G n) = L.G n := by
  let c : L.lattice → L.lattice := fun z => ⟨conj z.val, h _ z.property⟩
  have hi : Function.Involutive c := fun z => Subtype.ext (conj_conj z.val)
  let e : L.lattice ≃ L.lattice := ⟨c,c,hi,hi⟩
  rw [PeriodPair.G, Complex.conj_tsum]
  simp only [map_inv₀, map_pow]
  exact e.tsum_eq (fun z => ((z : ℂ)^n)⁻¹)

private theorem conj_full_j (ι : F.K →ₐ[ℚ] ℂ) (L : PeriodPair) (h : Presents ι 1 L) :
    conj L.ellipticLatticeModel.j = L.ellipticLatticeModel.j := by
  have stable : ∀ z ∈ L.lattice, conj z ∈ L.lattice := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := (h z).mp hz
    obtain ⟨b, hb⟩ := conj_order (F := F) (cmType ι) a
    refine (h _).mpr ⟨b, ?_, hb⟩
    change b ∈ (1 : Ideal (𝓞 F.K))
    rw [Ideal.one_eq_top]
    exact Submodule.mem_top
  rw [L.ellipticLatticeModel_j]
  simp only [PeriodPair.g₂, PeriodPair.g₃, map_div₀, map_mul, map_ofNat, map_pow, map_sub,
    conj_G L stable]

private theorem period_principal_real (ι : F.K →ₐ[ℚ] ℂ) (hK : NumberField.discr F.K < 0)
    (A : F.A) (hA : ClassGroup.mk0 A = 1) (L : PeriodPair) (hL : Presents ι A L) :
    conj L.ellipticLatticeModel.j = L.ellipticLatticeModel.j := by
  obtain ⟨M, hM⟩ := ideal_period (F := F) ι hK 1
  obtain ⟨v, hv⟩ := ideal_scale (F := F) 1 1 A (by simp [hA])
  rw [one_mul] at hv
  let u := Units.map ι.toMonoidHom v
  have he : M.lattice = (u • L).lattice := by
    apply Submodule.ext
    intro z
    rw [hM, mem_scaled]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, eq⟩ := (hv a).mpr ⟨a, ha, rfl⟩
      refine ⟨ι (b : F.K), (hL _).mpr ⟨b,hb,rfl⟩, ?_⟩
      exact (map_mul ι (v : F.K) (b : F.K)).symm.trans (congrArg ι eq)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hL _).mp hw
      obtain ⟨a, ha, eq⟩ := (hv _).mp ⟨b, hb, rfl⟩
      exact ⟨a, ha, (congrArg ι eq).trans (map_mul ι (v : F.K) (b : F.K))⟩
  rw [← PeriodPair.ellipticLatticeModel_j_eq_of_lattice_eq_smul he]
  exact conj_full_j (F := F) ι M hM

private theorem iso_j {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
    (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) : W.j = V.j := by
  obtain ⟨C, h, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one e he
  change C • W = V at h
  subst V
  exact (variableChange_j W C).symm

/-- Reality is independent of the representative of the principal class
and the basis chosen for its period lattice. -/
theorem models_principal_j_real {τ : F.K →ₐ[ℚ] Tate.K} (A : Models F τ)
    (hK : NumberField.discr F.K < 0) :
    Tate.conjugation Tate.embedding (A.D.W 1).j = (A.D.W 1).j := by
  obtain ⟨e, he, -⟩ := A.comparison 1
  have heq := iso_j (W := (A.L 1).ellipticLatticeModel) (V := (A.D.W 1).map Tate.embedding) e he
  rw [map_j] at heq
  apply Tate.embedding.injective
  rw [Tate.conjugation_apply, ← heq]
  exact period_principal_real (F := F) (complexType τ) hK (A.ideals 1) (A.cls 1) (A.L 1) (A.periods 1)

theorem principal_j_real {n : ℕ} (hs : SplitField n F) :
    Tate.conjugation Tate.embedding ((models (embeddings F) hs).D.W 1).j =
      ((models (embeddings F) hs).D.W 1).j :=
  models_principal_j_real _ (lt_trans hs.1 (by decide))

#print axioms principal_j_real
end PrimeTwists.Descent
