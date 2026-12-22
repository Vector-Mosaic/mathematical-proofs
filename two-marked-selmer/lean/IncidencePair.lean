import IncidenceAxis

/-!
# The two-slot support

A repeated-root certificate is needed only outside the exact rank-one
cover. The finite test list has no dependence on any prime or flag.
-/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

abbrev TestIndex := Fin 4 × Fin 4 × Corner × Corner

def pairTest (B : Tensor) (t : TestIndex) : ℤ :=
  Pencil.test (axisMatrix B t.1 t.2.1 t.2.2.1) (axisMatrix B t.1 t.2.1 t.2.2.2)

variable {B : Tensor} {r : ℝ}

theorem pairTest_size (hb : ∀ n, |(B n : ℝ)| ≤ r) (t : TestIndex) :
    |(pairTest B t:ℝ)| ≤ 32*r^4 :=
  Pencil.test_bound (fun _ _ => hb _) (fun _ _ => hb _)

variable {p : ℕ} [Fact p.Prime] {y : Flag p}

def vec (t : Flag p) (i : Fin 4) : Pencil.V p := Pencil.reduce (lift t i)

theorem independent {t u : Flag p} {i : Fin 4} (h : t i ≠ u i) :
    Pencil.wedge (vec t i) (vec u i) ≠ 0 := mt (det_eq_zero (t i) (u i)).mp h

theorem pair_primes (ha : Balanced y) (h₂ : (2:ZMod p) ≠ 0)
    (hb : ∀ n, |(B n : ℝ)| ≤ r) (hr : 8*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (hn : B ≠ 0) (hp : pairCase B y) :
    (∃ t : TestIndex, (p:ℤ) ∣ pairTest B t ∧ pairTest B t ≠ 0) ∨
      ∃ D : Finset (Fin 4), D.card = 2 ∧ integral B D := by
  obtain ⟨i,j,k,l,hd,h₀,h₁⟩ := hp
  have hr' : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2 := by nlinarith
  obtain ⟨s,hs'⟩ := live ha l hb hr' hn
  let u := update s l (y l)
  have hs : value B u ≠ 0 := hs'
  have hu : u l = y l := update_self ..
  have huk : y k ≠ u k := fun he => hs (h₀ _ he.symm hu)
  obtain ⟨t,ht'⟩ := live ha k hb hr' hn
  let v := update t k (y k)
  have ht : value B v ≠ 0 := ht'
  have hv : v k = y k := update_self ..
  have hvl : y l ≠ v l := fun he => ht (h₀ _ hv he.symm)
  let M := axisMatrix B k l
  let A := fun a => Pencil.bil (M a) (vec y k) (vec v l)
  let C := fun a => Pencil.bil (M a) (vec u k) (vec y l)
  let D := fun a => Pencil.bil (M a) (vec u k) (vec v l)
  have hf (a : Corner) : Pencil.bil (M a) (vec y k) (vec y l) = 0 := by
    rw [show Pencil.bil (M a) (vec y k) (vec y l) =
      cell B i j y (vertex a i) (vertex a j) from (cell_vertex hd a y).symm]
    apply h₀
    · simp [hd.2.1.symm,hd.2.2.2.1.symm]
    · simp [hd.2.2.1.symm,hd.2.2.2.2.1.symm]
  have hA (a : Corner) : A a = cell B i j v (vertex a i) (vertex a j) := by
    rw [cell_vertex hd]
    simp only [A,M,vec,lift_line,hv]
  have hC (a : Corner) : C a = cell B i j u (vertex a i) (vertex a j) := by
    rw [cell_vertex hd]
    simp only [C,M,vec,lift_line,hu]
  have hac (a b : Corner) : A a*C b = C a*A b := by
    rw [hA,hC,hA,hC]
    exact (h₁ u v hu hv _ _ _ _).symm
  by_cases hd' : ∃ a b, C a*D b ≠ D a*C b
  · obtain ⟨a,b,he⟩ := hd'
    have h := Pencil.certificate h₂ ha k rfl (independent huk) (independent hvl)
      (hf a) (hf b) (hac a b) he (fun _ _ => hb _) (fun _ _ => hb _) hr
    exact .inl ⟨(k,l,a,b),h.1,h.2.1⟩
  push Not at hd'
  obtain ⟨a,ha'⟩ := cell_nonzero hd.1 u hs
  have hq : C a ≠ 0 := by rwa [hC]
  have hprop (b : Corner) (m n : Fin 2) : C a * M b m n = C b * M a m n := by
    apply bilateral (independent huk) (independent hvl)
    · rw [hf,hf,mul_zero,mul_zero]
    · exact (hac a b).symm.trans (mul_comm _ _)
    · exact mul_comm (C a) (C b)
    exact (hd' a b).trans (mul_comm _ _)
  refine .inr ⟨{k,l},by simp [hd.2.2.2.2.2],?_⟩
  intro b c
  apply small hb hr'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (proportional_minor hd.2.2.2.2.2 hq C (M a) hprop b c)

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.pair_primes
