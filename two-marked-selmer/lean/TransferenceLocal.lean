import SingularFlags
import NodalLiftWeight

/-! # The simultaneous diagonal step at a smooth discriminant zero -/

namespace TwoMarked.NodalLift

open Orbit Glue SingularFlags
variable {p : ℕ} [Fact p.Prime]

theorem smooth_move (B : Mat ℤ) (hp : (p:ℚ_[p]) ≠ 0)
    (hs : Smooth ((Int.castRingHom (ZMod p)).mapMatrix B))
    (hd : (p:ℤ)^2 ∣ D B) :
    ∃ u : G' ℚ_[p], u ∈ integral p ∧
      LocalLift.integral (move (p:ℚ_[p]) hp • (u • ((Int.castRingHom ℚ_[p]).mapMatrix B))) := by
  rw [← completion_reduce p B] at hs
  obtain ⟨g,hg,hc,hp',hh,ht⟩ := exists_flag hs
  obtain ⟨u,_,hz,_,_,hn⟩ := normal_form (completion p B) g hg hc hp' hh ht
  refine ⟨_,integral_change u,?_⟩
  have hnorm : ‖asPadic (u • completion p B) 0 0‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    change ‖asPadic (u • completion p B) 0 0‖ =
      ‖QuarticGap.disc (QuarticGap.quarticOf (asPadic (u • completion p B)) 0)‖ at hn
    rw [hn, disc_invariant, completion_disc]
    obtain ⟨m,hm⟩ := hd
    rw [hm, Int.cast_mul, Int.cast_pow, Int.cast_natCast, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  have hple : ‖(p:ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p:=p) (p:ℤ)
  have hi := move_integral (asPadic_integral _) ((singles_eq_zero_iff _).mp hz) hp hple hnorm
  rw [← completion_eq]
  unfold asPadic at hi ⊢
  rwa [G'.map_smul] at hi

end TwoMarked.NodalLift

#print axioms TwoMarked.NodalLift.smooth_move

