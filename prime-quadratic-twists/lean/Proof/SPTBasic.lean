import PrimeTwists.SeedDetection

/-!
# Integral Tate coordinates at any prime

The fixed basis over ℤ_[ℓ] is projected to every finite level. Surjectivity
of the projections and equality of the two finite cardinalities identify
the resulting coordinates with the whole group of geometric ℓ^j-torsion.
-/

noncomputable section
namespace PrimeTwists.ShaProof
open Matrix TauCeti
open scoped Classical WeierstrassCurve ComplexConjugate

variable (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime]

def red (j : ℕ) : (Fin 2 → ℤ_[ℓ]) →+ (Fin 2 → ZMod (ℓ ^ j)) where
  toFun v := PadicInt.toZModPow j ∘ v
  map_zero' := by ext i; exact map_zero _
  map_add' x y := by ext i; exact map_add _ _ _

def redMat (j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ] →+*
    Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ j)) := (PadicInt.toZModPow j).mapMatrix

theorem red_mulVec (j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (v : Fin 2 → ℤ_[ℓ]) :
    red ℓ j (A *ᵥ v) = redMat ℓ j A *ᵥ red ℓ j v := by
  funext i
  exact (PadicInt.toZModPow j).map_dotProduct (A i) v

theorem surjective_red (j : ℕ) : Function.Surjective (red ℓ j) := by
  intro v
  refine ⟨fun i => ((v i).val : ℤ_[ℓ]), ?_⟩
  funext i
  change PadicInt.toZModPow j ((v i).val : ℤ_[ℓ]) = v i
  rw [map_natCast, ZMod.natCast_zmod_val]

def tateBasis : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (Tate.Points E.model)) :=
  (Pi.basisFun ℤ_[ℓ] (Fin 2)).map
    ((E.model⁄Tate.K).nonempty_linearEquiv_tateModule (ℓ := ℓ)
      (Nat.cast_ne_zero.mpr (NeZero.ne ℓ))).some.symm

def ρ : GQ →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ] :=
  (LinearMap.toMatrixAlgEquiv (tateBasis E ℓ)).toMonoidHom.comp
    (E.model.tateModuleGaloisRepresentation ℓ)

theorem ρ_apply (g : GQ) :
    ρ E ℓ g = LinearMap.toMatrix (tateBasis E ℓ) (tateBasis E ℓ)
      (E.model.tateModuleGaloisRepresentation ℓ g) := rfl

theorem det_ρ (g : GQ) :
    (ρ E ℓ g).det = ((cyclotomicCharacter Tate.K ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
  rw [ρ_apply, LinearMap.det_toMatrix]
  exact det_tateModuleGaloisRepresentation (W := E.model) (ℓ := ℓ)
    (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) g

theorem det_level (j : ℕ) (g : GQ) :
    (redMat ℓ j (ρ E ℓ g)).det =
      PadicInt.toZModPow j (cyclotomicCharacter Tate.K ℓ g.toRingEquiv : ℤ_[ℓ]) := by
  rw [← det_ρ, RingHom.map_det]
  rfl

private theorem conjugation_pow (n : ℕ) (t : Tate.K) (ht : t ^ ℓ ^ n = 1) : cc t * t = 1 := by
  apply Tate.embedding.injective
  have hpow : Tate.embedding t ^ ℓ ^ n = 1 := by rw [← map_pow, ht, map_one]
  have hn : ℓ ^ n ≠ 0 := pow_ne_zero _ (NeZero.ne ℓ)
  rw [map_mul, cc, Tate.conjugation_apply, map_one,
    ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow hn)]
  exact inv_mul_cancel₀ (by
    intro h
    rw [h, zero_pow hn] at hpow
    exact zero_ne_one hpow)

theorem det_cc : (ρ E ℓ cc).det = -1 := by
  rw [det_ρ, cyclotomicCharacter_eq_neg_one ℓ (g := cc.toRingEquiv) (conjugation_pow ℓ)]
  rfl

theorem repr_ρ (g : GQ) (x : TateModule ℓ (Tate.Points E.model)) :
    ρ E ℓ g *ᵥ (tateBasis E ℓ).equivFun x =
      (tateBasis E ℓ).equivFun (E.model.tateModuleGaloisRepresentation ℓ g x) := by
  rw [ρ_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]

def atLevel (j : ℕ) : (Fin 2 → ZMod (ℓ ^ j)) →+ TateModuleLevel ℓ (Tate.Points E.model) j where
  toFun v := ∑ i, v i • TateModule.proj j (tateBasis E ℓ i)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem atLevel_red (j : ℕ) (x : TateModule ℓ (Tate.Points E.model)) :
    atLevel E ℓ j (red ℓ j ((tateBasis E ℓ).equivFun x)) = TateModule.proj j x := by
  conv_rhs => rw [← (tateBasis E ℓ).sum_repr x, map_sum]
  simp only [TateModule.proj_smul]
  rfl

theorem atLevel_bijective (j : ℕ) : Function.Bijective (atLevel E ℓ j) := by
  have hcard (n : ℕ) : Nat.card (TateModuleLevel ℓ (Tate.Points E.model) n) = (ℓ ^ n) ^ 2 :=
    (E.model⁄Tate.K).natCard_tateModuleLevel (ℓ := ℓ) (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)) n
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (NeZero.ne ℓ) hcard) j y
    exact ⟨_, atLevel_red E ℓ j x⟩
  · rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The finite coordinates, as a linear equivalence over the residue ring. -/
def levelEquiv (j : ℕ) : (Fin 2 → ZMod (ℓ ^ j)) ≃ₗ[ZMod (ℓ ^ j)]
    TateModuleLevel ℓ (Tate.Points E.model) j :=
  (AddEquiv.ofBijective _ (atLevel_bijective E ℓ j)).toLinearEquiv fun a x => by
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

def tors (j : ℕ) : (Fin 2 → ZMod (ℓ ^ j)) →+ Tate.Points E.model :=
  (AddSubgroup.torsionBy (Tate.Points E.model) ((ℓ ^ j : ℕ) : ℤ)).subtype.comp (atLevel E ℓ j)

theorem tors_red (j : ℕ) (x : TateModule ℓ (Tate.Points E.model)) :
    tors E ℓ j (red ℓ j ((tateBasis E ℓ).equivFun x)) =
      (TateModule.proj j x : Tate.Points E.model) :=
  congrArg Subtype.val (atLevel_red E ℓ j x)

theorem tors_faithful (j : ℕ) : Function.Injective (tors E ℓ j) :=
  Subtype.val_injective.comp (atLevel_bijective E ℓ j).1

theorem tors_kernel (j : ℕ) (x : Tate.Points E.model) :
    (ℓ ^ j : ℕ) • x = 0 ↔ ∃ v, tors E ℓ j v = x := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (atLevel_bijective E ℓ j).2 ⟨x, AddSubgroup.torsionBy.nsmul_iff.2 h⟩
    exact ⟨v, congrArg Subtype.val hv⟩
  · rintro ⟨v, rfl⟩
    exact AddSubgroup.torsionBy.nsmul_iff.mp (atLevel E ℓ j v).2

theorem tors_compatible (j : ℕ) (v : Fin 2 → ℤ_[ℓ]) :
    ℓ • tors E ℓ (j+1) (red ℓ (j+1) v) = tors E ℓ j (red ℓ j v) := by
  obtain ⟨x, rfl⟩ := (tateBasis E ℓ).equivFun.surjective v
  rw [tors_red, tors_red]
  simpa only [tateModuleTransition_apply] using congrArg Subtype.val (TateModule.proj_succ x j)

theorem tors_equivariant (j : ℕ) (g : GQ) (v : Fin 2 → ZMod (ℓ ^ j)) :
    Tate.act E.model g (tors E ℓ j v) = tors E ℓ j (redMat ℓ j (ρ E ℓ g) *ᵥ v) := by
  obtain ⟨y, rfl⟩ := surjective_red ℓ j v
  obtain ⟨x, rfl⟩ := (tateBasis E ℓ).equivFun.surjective y
  rw [← red_mulVec, repr_ρ, tors_red, tors_red]
  exact (E.model.coe_proj_tateModuleGaloisRepresentation g x j).symm

#print axioms det_ρ
#print axioms det_cc
#print axioms det_level
#print axioms levelEquiv
#print axioms tors_kernel
#print axioms tors_equivariant

end PrimeTwists.ShaProof
