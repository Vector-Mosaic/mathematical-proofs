import ProjectionBasic
import OrbitGeometric

/-!
# Reading the retained mark from the centered matrix

The apparent loss of one scalar in S disappears on centering J·S.
The centered characteristic polynomial determines the retained mark
and the short Weierstrass equation exactly. A fixed label also fixes
the discarded scalar and the determinant. The remaining right factor
is then a split special isometry over the ground field.
-/

noncomputable section
namespace TwoMarked.Projection
open Orbit
open Matrix hiding J gram
open Polynomial

variable {K : Type} [Field K] [CharZero K]
variable {B D : Mat K} {a b r s a' b' r' s' : K}

theorem trace_front (h : label B = (a,b,r,s)) :
    (gram Bᵀ).trace = 2*a := by
  rw [Matrix.trace_eq_neg_charpoly_coeff, gram_front_charpoly, (fiber_eq.mp h).2]
  simp only [Fintype.card_fin, show 4-1 = (3:ℕ) by decide, quartic, coeff_add, coeff_sub,
    coeff_C, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X]
  norm_num

theorem front_shift (hb : label B = (a,b,r,s)) (hd : label D = (a',b',r',s'))
    (h : front B = front D) :
    gram Bᵀ - gram Dᵀ = ((a-a')/2) • (1 : Mat K) := by
  obtain ⟨t,ht⟩ := gram_front_shift h
  have et := congrArg Matrix.trace ht
  rw [Matrix.trace_sub, trace_front hb, trace_front hd, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at et
  rw [ht, show (a-a')/2 = t by linear_combination et / 4]

theorem centered_eval (hb : label B = (a,b,r,s)) (hd : label D = (a',b',r',s'))
    (h : front B = front D) (t : K) :
    (quartic a b r s).eval (t+a/2) = (quartic a' b' r' s').eval (t+a'/2) := by
  rw [← (fiber_eq.mp hb).2, ← (fiber_eq.mp hd).2, ← gram_front_charpoly,
    ← gram_front_charpoly D, Matrix.eval_charpoly, Matrix.eval_charpoly]
  congr 1
  rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    ← Matrix.smul_one_eq_diagonal]
  rw [show t+a/2 = (a-a')/2 + (t+a'/2) by ring, add_smul, ← front_shift hb hd h]
  abel

def coordU (a r : K) : K := a^2 + 12*r
def coordV (a b r : K) : K := a*r + b
def coordW (a b r s : K) : K := (r+2*s)^2 - a^2*r/2 - 2*a*b + a^4/16

theorem quartic_center (a b r s t : K) :
    (quartic a b r s).eval (t+a/2) =
    t^4 - coordU a r / 2 * t^2 - 4 * coordV a b r * t + coordW a b r s := by
  simp [quartic, coordU, coordV, coordW]
  ring

theorem recover_center (hb : label B = (a,b,r,s)) (hd : label D = (a',b',r',s'))
    (h : front B = front D) :
    coordU a r = coordU a' r' ∧ coordV a b r = coordV a' b' r' ∧
      coordW a b r s = coordW a' b' r' s' := by
  have h0 := centered_eval hb hd h 0
  have h1 := centered_eval hb hd h 1
  have hm := centered_eval hb hd h (-1)
  rw [quartic_center, quartic_center] at h0 h1 hm
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 2*h0 - h1 - hm
  · linear_combination (hm-h1) / 8
  · linear_combination h0

theorem recover_orbit_front (hb : label B = (a,b,r,s)) (hd : label D = (a,b,r,s))
    (hr : r+2*s ≠ 0) (h : front B = front D) : ∃ g : G' K, g • B = D := by
  have ht : gram Bᵀ = gram Dᵀ := sub_eq_zero.mp (by simpa using front_shift hb hd h)
  have hu : IsUnit Bᵀ.det := by rw [det_transpose, det_of_label hb]; exact isUnit_iff_ne_zero.mpr hr
  have he : Bᵀ.det = Dᵀ.det := by
    rw [det_transpose,det_transpose,det_of_label hb,det_of_label hd]
  have hg : Bᵀᵀ * J * Bᵀ = Dᵀᵀ * J * Dᵀ := by rw [← J_gram, ← J_gram, ht]
  obtain ⟨L,R,hL,hR⟩ := pair_of_special (match_special hu he hg)
  refine ⟨⟨![1,1,L,R], by simp [Orbit.factor,hL]⟩, ?_⟩
  change pair (1 : Orbit.Small K) 1 * B * (pair L R)ᵀ = D
  rw [pair_one, Matrix.one_mul, ← hR]
  have ht' := congrArg Matrix.transpose (Matrix.nonsing_inv_mul_cancel_right Bᵀ Dᵀ hu)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at ht'

end TwoMarked.Projection

