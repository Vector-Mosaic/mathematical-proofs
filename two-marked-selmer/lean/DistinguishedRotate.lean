import DistinguishedMany

open Finset
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

variable {a b u v w : ℤ} {p : ℕ} [Fact p.Prime] {R ρ h₀ : ℝ}

theorem Height.cycle (h : Height a b u v w R) : Height a b w u v R :=
  ⟨h.r_one,h.a_bound,h.b_bound,h.h_bound,h.r_bound,h.s_bound⟩

def rotate (i : Fin 3) (x : Label) : Label :=
  if i=0 then x else if i=1 then (x.1,x.2.1,third x,x.2.2.1)
  else (x.1,x.2.1,x.2.2.2,third x)

lemma rotate_inj (i : Fin 3) : Function.Injective (rotate i) := by
  rintro ⟨a,b,u,v⟩ ⟨a',b',u',v'⟩
  fin_cases i <;> simp [rotate,third] <;> omega

lemma Chart.find_slot (τ : Chart p a b u v w) (Z : Zone ρ R h₀) (hp : ρ^2=p)
    (hh : Height a b u v w R) (ha : Avoid a b u v w) :
    ∃ (y : Col) (n l : ℕ), Fit (change ρ R τ.v) y R n l := by
  obtain ⟨y,n,hy⟩ := plane_reduction (change_det Z.rho_pos (zero_lt_one.trans_le hh.r_one) τ.v)
  have hb := τ.shape_bound hh Z.rho_pos hp (dy_one n) hy ha
  obtain ⟨m,hm,hm'⟩ := hy.clip (dy_one _) hh.r_one hb
  have hn := (Z.side_bound (dy_one m) (enlarge hm' (by norm_num))).1
  obtain ⟨l,h₁,h₂⟩ := exists_nat_pow_near (Col.integer_gap (Col.a_ne (dy_one _) hn))
    (by norm_num : (1:ℝ)<2)
  rw [pow_succ,mul_comm] at h₂
  exact ⟨y,m,l,hm',hm,h₁,h₂.le⟩

theorem Chart.prepare (τ : Chart p a b u v w) (Z : Zone ρ R h₀) (hp : ρ^2=p)
    (hh : Height a b u v w R) (hthird : w = -u-v)
    (ha : Avoid a b u v w) (hb : Avoid a b w u v) (hc : Avoid a b v w u) :
    ∃ (i : Fin 3) (q : Shape), many q R h₀ (rotate i (a,b,u,v)) := by
  have hr := zero_lt_one.trans_le hh.r_one
  obtain ⟨x,n,hx⟩ := plane_reduction (change_det Z.rho_pos (sq_pos_of_pos hr) τ.u)
  have hx' := enlarge hx (by norm_num : (3:ℝ) ≤ 144)
  obtain ⟨y,m,A,hy⟩ := τ.find_slot Z hp hh ha
  obtain ⟨d,k,D,hd⟩ := τ.cycle.find_slot Z hp hh.cycle hb
  obtain ⟨z,l,B,hz⟩ := τ.cycle.cycle.find_slot Z hp hh.cycle.cycle hc
  rcases le_total (dy A) (dy B) with ab|ab
  · rcases le_total (dy B) (dy D) with bd|bd
    · exact ⟨0,_,τ.many_codes hh hthird Z hp hx' hy hz hd (ab.trans bd) bd⟩
    · refine ⟨1,⟨n,k,m,l,D,A,B⟩,?_⟩
      have := τ.cycle.many_codes hh.cycle (by omega) Z hp hx' hd hy hz bd ab
      simpa [rotate,third,hthird] using this
  · rcases le_total (dy A) (dy D) with ad|ad
    · exact ⟨0,_,τ.many_codes hh hthird Z hp hx' hy hz hd ad (ab.trans ad)⟩
    · refine ⟨2,⟨n,l,k,m,B,D,A⟩,?_⟩
      have := τ.cycle.cycle.many_codes hh.cycle.cycle (by omega) Z hp hx' hz hd hy ab ad
      simpa [rotate,third,hthird] using this

end TwoMarked.Distinguished
