import XRed
import ECParamSpecialization

/-!
# The chosen class points on the common fibre at 103

Transport the original algebraic family to good equations at the chosen
place. Each marked point specializes on the same character line and retains
its exact order. Thus any generator of that line gives the original class
value under the explicit level-eleven formula.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

theorem param11_family {F : Domain} (hs : SplitField 11 F) (s : Fibre E 103)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod 11) :
    ∃ D : Family s.field F (residue s F (embeddings F)),
      ∀ (i : F.Pic) (T : (D.W i).toAffine.Point), addOrderOf T = 11 →
        Line (F := F) (D.action i) q T →
          s.red (param11.images F q i) = toSmall s (out T) := by
  let A := models (embeddings F) hs
  have hp : 3 < 103 := by decide
  have hc : Nat.Coprime 103 11 := by decide
  have hn : (11 : s.field) ≠ 0 := by
    have h : ((11 : ℕ) : s.field) ≠ 0 :=
      fun hz => (by decide : ¬ 103 ∣ 11) ((CharP.cast_eq_zero_iff s.field 103 _).mp hz)
    simpa using h
  have : (base s.field).IsElliptic := by rw [toSmall_eq s]; infer_instance
  obtain ⟨R,hR⟩ := integral_family s hp A.D hs
  refine ⟨R.fibre hp, ?_⟩
  intro i T ht lt
  obtain ⟨e,he,hi⟩ := hR i
  obtain ⟨U,hu,lu,hU⟩ := A.sample_spec param11 hs q i
  have hv := preserved_order e (by rw [he]; exact Nat.coprime_one_left _) U hu
  obtain ⟨hz,lz⟩ := R.reduce_line hp hc hv (hi.maps lu)
  obtain ⟨k,hk,rfl⟩ := unit_multiple hz ht (line_multiples _ hs hn q _ _ ht hz lt lz)
  rw [param11.images_eq hs, ← hU, ← param11.overQbar_iso _ _ e he U hu]
  exact (param11_red s (R.model i) _ hv).trans
    (congrArg (toSmall s) (out_gen _ hz k hk).symm)

#print axioms param11_family

end PrimeTwists.Marked11
