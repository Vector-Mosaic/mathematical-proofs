import IncidenceMinor

/-!
# Recovering the exact rank-one integral flattening

The bound needed for balance already makes every 2-by-2 minor smaller
than p. In particular this stratum requires no elimination or sieve.
-/

namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

abbrev Corner := Fin 4 → Fin 2

def join (a b : Corner) (D : Finset (Fin 4)) : Corner := fun i => if i ∈ D then a i else b i

def integral (B : Tensor) (D : Finset (Fin 4)) : Prop :=
  ∀ a b : Corner, B (index a) * B (index b) =
    B (index (join a b D)) * B (index (join b a D))

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {r : ℝ}

theorem small (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (a b c d : Fin 16)
    (h : (p : ℤ) ∣ B a * B b - B c * B d) : B a * B b = B c * B d := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hpow : ((p : ℝ)^((49 : ℝ)/100))^2 ≤ p := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hp (show (49:ℝ)/100 * ↑(2:ℕ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
  have hs (i j : Fin 16) : |(B i : ℝ) * B j| ≤ r^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  by_contra hn
  have hh := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (show (p : ℤ) ∣ |B a * B b - B c * B d| by rw [dvd_abs]; exact h)
  have h₁ : (p : ℝ) ≤ |(B a : ℝ) * B b - B c * B d| := by exact_mod_cast hh
  exact (hr.trans_le hpow).not_ge <|
    h₁.trans ((abs_sub _ _).trans ((add_le_add (hs a b) (hs c d)).trans_eq (two_mul _).symm))

theorem integer_minor (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (D : Finset (Fin 4)) (h : ∀ t u : Flag p, minor B D t u = 0) :
    integral B D := by
  intro a b
  have he (s t : Corner) :
      mix (vertex (p := p) s) (vertex t) D = vertex (join s t D) := by
    funext i
    by_cases hi : i ∈ D <;> simp [mix,vertex,join,hi]
  have hh := h (vertex a) (vertex b)
  simp only [minor,he,value,eval_vertex] at hh
  apply small hb hr
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hh

theorem plane_integral (X : Finset (Flag p)) (ha : ∀ x ∈ X, Balanced x)
    (h₂ : (2:ZMod p) ≠ 0) (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (hp : planeWitness (X.filter fun x => B ∈ A x)) :
    ∃ D : Finset (Fin 4), D.card = 2 ∧ integral B D := by
  obtain ⟨x,_,y,_,hx,hy,ho,hs⟩ := plane_reduction X ha h₂ hb hr hn hp
  obtain ⟨D,hd,hm⟩ := split_minor hx hy ho hs
  exact ⟨D,hd,integer_minor hb hr D hm⟩

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.plane_integral
