import LocalLiftClass

/-! Ordered real roots and the two possible components of an elliptic curve. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift.RealPlace
open WeierstrassCurve WeierstrassCurve.Affine Polynomial

abbrev g (W : WeierstrassCurve ℝ) := G W.b₂ W.b₄ W.b₆
abbrev t (W : WeierstrassCurve ℝ) := T W.b₂ W.b₄

lemma max_root (W : WeierstrassCurve ℝ) :
    ∃ R, g W R = 0 ∧ ∀ x, g W x = 0 → x ≤ R := by
  let f : Polynomial ℝ := C 4 * X^3 + C W.b₂ * X^2 + C (2*W.b₄) * X + C W.b₆
  have hf : f.natDegree = 3 := by unfold f; compute_degree!
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f:=f) (by rw [hf]; decide)
  have hx' := (mem_roots hf0).mpr hx
  let s := f.roots.toFinset
  have hs : s.Nonempty := ⟨x,Multiset.mem_toFinset.mpr hx'⟩
  have hf' (a : ℝ) : a ∈ s ↔ g W a = 0 := by
    rw [show s = _ from rfl, Multiset.mem_toFinset, mem_roots hf0]
    simp [f,g,G,IsRoot]
  exact ⟨s.max' hs,(hf' _).mp (s.max'_mem hs),fun z hz => s.le_max' z ((hf' z).mpr hz)⟩

variable {W : WeierstrassCurve ℝ} {R : ℝ}

def ordinate (W : WeierstrassCurve ℝ) (x V : ℝ) := (V-W.a₁*x-W.a₃)/2

lemma ordinate_eq (W : WeierstrassCurve ℝ) (x V : ℝ) :
    2*ordinate W x V + W.a₁*x+W.a₃ = V := by unfold ordinate; ring

lemma affine_point [W.IsElliptic] {x V : ℝ} (h : V^2 = g W x) :
    W.toAffine.Nonsingular x (ordinate W x V) := by
  rw [← equation_iff_nonsingular,complete,ordinate_eq]; exact h

lemma simple [W.IsElliptic] (hR : g W R = 0) : t W R ≠ 0 := by
  have hp := affine_point (W:=W) (x:=R) (V:=0) (by rw [hR];norm_num)
  rw [nonsingular_iff] at hp
  intro he
  unfold t T b₂ b₄ at he
  rcases hp.2 with h | h
  · apply h
    simp only [ordinate]
    linear_combination -he/2
  · apply h
    simp only [ordinate]
    ring

structure TopRoot (W : WeierstrassCurve ℝ) (R : ℝ) : Prop where
  root : g W R = 0
  last : ∀ x, g W x = 0 → x ≤ R
  pos : 0 < t W R
  above : ∀ x, R < x → 0 < g W x

theorem classify [W.IsElliptic] (hR : g W R = 0) (hmax : ∀ x, g W x = 0 → x ≤ R) :
    TopRoot W R ∧
      ((∀ x, x < R → g W x < 0) ∨
        ∃ L U, L < U ∧ U < R ∧ ∀ x, g W x = 4*(x-L)*(x-U)*(x-R)) := by
  let k := R+W.b₂/4
  let v := 4*R^2+W.b₂*R+2*W.b₄-k^2
  have hfac (x : ℝ) : g W x = (x-R)*((2*x+k)^2+v) := by
    dsimp [g,G,k,v] at *
    linear_combination hR
  have ht : 2*t W R = (2*R+k)^2+v := by dsimp [k,v,t,T];ring
  by_cases hv : 0 < v
  · have hpos (x : ℝ) : 0 < (2*x+k)^2+v := by positivity
    refine ⟨⟨hR,hmax,by linarith [hpos R],?_⟩,Or.inl ?_⟩
    · intro x hx; rw [hfac]; exact mul_pos (sub_pos.mpr hx) (hpos x)
    · intro x hx
      rw [hfac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (hpos x)
  let L := (-k-Real.sqrt (-v))/2
  let U := (-k+Real.sqrt (-v))/2
  have hsq := Real.sq_sqrt (show 0 ≤ -v by linarith)
  have huv (x : ℝ) : g W x = 4*(x-L)*(x-U)*(x-R) := by
    rw [hfac]
    dsimp [L,U]
    linear_combination (x-R)*hsq
  have hlu : L ≤ U := by dsimp [L,U];linarith [Real.sqrt_nonneg (-v)]
  have hu : U ≤ R := hmax U (by rw [huv];ring)
  have hlt : L < U := by
    refine lt_of_le_of_ne hlu ?_
    intro h
    apply simple (W:=W) (R:=U) (by rw [huv];ring)
    dsimp [L,U] at h
    have hz : Real.sqrt (-v) = 0 := by linarith
    rw [hz] at hsq
    have hv0 : v = 0 := by linarith
    have hq : 2*U+k=0 := by dsimp [U];linarith
    have hT : t W U = ((2*U+k)^2+v)/2 + 2*(U-R)*(2*U+k) := by
      dsimp [t,T,k,v]; ring
    rw [hT,hq,hv0]; ring
  have hUR : U < R := by
    refine lt_of_le_of_ne hu ?_
    intro he
    have hq : 2*R+k = Real.sqrt (-v) := by rw [← he];dsimp [U];ring
    rw [hq,hsq] at ht
    apply simple hR; linarith
  have ht' : 2*t W R = 4*(R-L)*(R-U) := by
    rw [ht]
    dsimp [L,U]
    linear_combination hsq
  refine ⟨⟨hR,hmax,?_,?_⟩,Or.inr ⟨L,U,hlt,hUR,huv⟩⟩
  · have := mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (sub_pos.mpr (hlt.trans hUR))) (sub_pos.mpr hUR)
    linarith only [this,ht']
  · intro x hx
    rw [huv]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (hlt.trans (hUR.trans hx))))
      (sub_pos.mpr (hUR.trans hx))) (sub_pos.mpr hx)
end TwoMarked.LocalLift.RealPlace
