import CovolumePUnchart

/-!
# Disjoint charts of the full integral p-adic group

Each chart uses one coset in the effective group and four copies of the
unimodular residue chart. No multiplicity remains at any prime.
-/
noncomputable section
open Matrix Set MeasureTheory TwoMarked.Orbit TwoMarked.Jacobian.PadicVolume
open scoped MatrixGroups ENNReal
namespace TwoMarked.Covolume

def cosetAssembly {A : Type} [Group A] (H : Subgroup A) : (A ⧸ H) × H ≃ A where
  toFun x := x.1.out * x.2.val
  invFun a := (QuotientGroup.mk a,⟨(QuotientGroup.mk a : A ⧸ H).out⁻¹ * a,
    QuotientGroup.eq.mp (Quotient.out_eq' _)⟩)
  left_inv x := by
    have he : (QuotientGroup.mk (x.1.out * x.2.val) : A ⧸ H) = x.1 :=
      (QuotientGroup.mk_mul_of_mem _ x.2.property).trans (Quotient.out_eq' _)
    refine Prod.ext he (Subtype.ext ?_)
    change (QuotientGroup.mk (x.1.out * x.2.val) : A ⧸ H).out⁻¹ * (x.1.out * x.2.val) = x.2.val
    rw [he,inv_mul_cancel_left]
  right_inv _ := mul_inv_cancel_left _ _

variable (p : ℕ) [Fact p.Prime]

def localCoord : LocalIndex p × ↥(localSource p) ≃ ↥(Glue.K p) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.ofBijective _ principal_bijective).trans
    (Equiv.ofBijective _ effective_bijective))).trans
    ((cosetAssembly (effectivePrincipal p)).trans (Glue.KEquiv p).toEquiv)

def localCenter (k : LocalIndex p) : G' ℚ_[p] :=
  G'.map (algebraMap ℤ_[p] ℚ_[p]) (G.repr k.out)

def localLift (z : ↥(localSource p)) : G' ℚ_[p] :=
  G'.map (algebraMap ℤ_[p] ℚ_[p]) (liftFour (principalElement z).val)

theorem localCoord_apply (k : LocalIndex p) (z : ↥(localSource p)) :
    (localCoord p (k,z)).val = project (localCenter p k * localLift p z) := by
  change G.map (algebraMap ℤ_[p] ℚ_[p]) (k.out * project (liftFour (principalElement z).val)) = _
  rw [localCenter,localLift,map_mul,map_mul,G.map_project,
    ← G.map_project _ (G.repr k.out),G.project_repr]

theorem localLift_val (z : ↥(localSource p)) (i : Fin 4) :
    (localLift p z).val i = Jacobian.chart (z.val i) :=
  slInteger_coe (projection z i)

theorem localSource_nonzero (z : ↥(localSource p)) (i : Fin 4) :
    1 + z.val i 0 ≠ 0 := first_nonzero (projection z i)

def localParamMeasure : Measure (LocalParam p) :=
  Measure.pi (fun _ : Fin 4 => Measure.pi (fun _ : Fin 3 => scalar p))

theorem localSource_measurable : MeasurableSet (localSource p) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_closedBall

theorem localSource_volume :
    localParamMeasure p (localSource p) = ENNReal.ofReal (radius p (level p) ^ 12) := by
  have hn : 0 ≤ radius p (level p) := by unfold radius; positivity
  rw [localParamMeasure,localSource,Measure.pi_pi]
  simp [tripleSource,localDisc,Measure.pi_pi,scalar_volume,ENNReal.ofReal_pow hn,← pow_mul]

theorem local_volume :
    ∑ _ : LocalIndex p, localParamMeasure p (localSource p) = ENNReal.ofReal (groupLocal p) := by
  rw [← local_index_volume p,ENNReal.ofReal_mul (by positivity),localSource_volume,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_natCast,
      Nat.card_eq_fintype_card]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.localCoord_apply
#print axioms TwoMarked.Covolume.local_volume
