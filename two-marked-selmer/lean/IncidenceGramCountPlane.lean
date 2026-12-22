import IncidenceGram

/-!
# Integral coordinates for the last row of a shifted Gram matrix

On the last row z, the Schur equations have the form C z = k and
D(z,z) + E z + f = 0. The two rows u,v span the radical of D. The
linear constraint kills u but not v, and the linear term E is nonzero
on u. These three properties suffice for the conic reduction.
-/

noncomputable section
namespace TwoMarked.Incidence.Gram

structure Frame where
  u : Row
  v : Row
  C : Row →ₗ[ℤ] ℤ
  D : Row →ₗ[ℤ] Row →ₗ[ℤ] ℤ
  E : Row →ₗ[ℤ] ℤ
  k : ℤ
  f : ℤ
  Cu : C u = 0
  Cv : C v ≠ 0
  Eu : E u ≠ 0
  Du : ∀ y, D u y = 0
  Dv : ∀ y, D v y = 0
  symm : ∀ x y, D x y = D y x
  rad : ∀ x, (∀ y, D x y = 0) → ∃ a b d : ℤ, d ≠ 0 ∧ d • x = a • u + b • v

namespace Frame

def e (i : Fin 4) : Row := Pi.single i 1

@[simp] theorem e_apply (i j : Fin 4) : e i j = if j = i then 1 else 0 := by
  simp [e,Pi.single_apply]

theorem decompose (x : Row) : x = ∑ i, x i • e i := by
  ext j
  simp [Finset.sum_apply]

variable (A : Frame)

/-- The pivot p eliminates the linear constraint. The coordinate i
separates the remaining copies of the radical direction u. -/
structure Chart where
  i : Fin 4
  p : Fin 4
  j : Fin 4
  k : Fin 4
  ui : A.u i ≠ 0
  cp : A.C (e p) ≠ 0
  ip : i ≠ p
  ij : i ≠ j
  ik : i ≠ k
  jp : j ≠ p
  kp : k ≠ p
  jk : j ≠ k
  all : ∀ a : Fin 4, a = i ∨ a = p ∨ a = j ∨ a = k

theorem exists_chart : Nonempty A.Chart := by
  obtain ⟨p,hp⟩ : ∃ p, A.C (e p) ≠ 0 := by
    by_contra! h
    apply A.Cv
    rw [decompose A.v]
    simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
  obtain ⟨i,hi,hui⟩ : ∃ i, i ≠ p ∧ A.u i ≠ 0 := by
    by_contra! h
    have h₀ : A.u = A.u p • e p := by
      ext j
      by_cases hj : j = p
      · simp [hj]
      · simp [hj,h j hj]
    have hup : A.u p = 0 := by
      have := A.Cu
      rw [h₀, map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_right hp
    exact A.Eu (by rw [h₀,hup,zero_smul,map_zero])
  have hrest : ∀ i p : Fin 4, i ≠ p → ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ p ∧
      k ≠ p ∧ j ≠ k ∧ ∀ a : Fin 4, a = i ∨ a = p ∨ a = j ∨ a = k := by decide
  obtain ⟨j,k,hij,hik,hjp,hkp,hjk,ha⟩ := hrest i p hi
  exact ⟨⟨i,p,j,k,hui,hp,hi,hij,hik,hjp,hkp,hjk,ha⟩⟩

variable {A}

namespace Chart
variable (s : A.Chart)

def c := A.C (e s.p)
def d := A.u s.i

def dir (j : Fin 4) : Row := s.c • e j - A.C (e j) • e s.p

theorem dir_kernel (j : Fin 4) : A.C (s.dir j) = 0 := by
  rw [dir,c,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

theorem dir_i (j : Fin 4) (h : s.i ≠ j) : s.dir j s.i = 0 := by
  simp [dir,h,s.ip]

theorem expand (x : Row) (hx : x s.i = 0) :
    s.c • x = A.C x • e s.p + x s.j • s.dir s.j + x s.k • s.dir s.k := by
  have he : x = x s.p • e s.p + x s.j • e s.j + x s.k • e s.k := by
    ext a
    rcases s.all a with rfl|rfl|rfl|rfl <;>
      simp [hx,s.ij,s.ik,s.ip,s.jp,s.kp,s.jk,s.jp.symm,s.kp.symm,s.jk.symm]
  have hc := congrArg A.C he
  rw [map_add,map_add,map_smul,map_smul,map_smul] at hc
  rw [hc,congrArg (fun z => s.c • z) he]
  ext a
  simp only [dir,c,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem radical (x : Row) (hi : x s.i = 0) (hc : A.C x = 0)
    (hd : ∀ y, A.D x y = 0) : x = 0 := by
  obtain ⟨a,b,n,hn,he⟩ := A.rad x hd
  have hC := congrArg A.C he
  rw [map_add,map_smul,map_smul,map_smul,hc,A.Cu,smul_zero,smul_zero,
    zero_add,smul_eq_mul] at hC
  have h₁ := (mul_eq_zero.mp hC.symm).resolve_right A.Cv
  rw [h₁,zero_smul,add_zero] at he
  have h₂ := congrFun he s.i
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hi,mul_zero] at h₂
  rw [(mul_eq_zero.mp h₂.symm).resolve_right s.ui,zero_smul] at he
  ext i
  exact (mul_eq_zero.mp (show n*x i = 0 from congrFun he i)).resolve_left hn

theorem linear_zero (L : Row →ₗ[ℤ] ℤ) (h₁ : L A.u = 0) (h₂ : L A.v = 0)
    (hj : L (s.dir s.j) = 0) (hk : L (s.dir s.k) = 0) (y : Row) : L y = 0 := by
  let Y := A.C A.v • y - A.C y • A.v
  let Z := A.u s.i • Y - Y s.i • A.u
  have hY : A.C Y = 0 := by
    simp only [Y,map_sub,map_smul,smul_eq_mul]
    ring
  have hZ : A.C Z = 0 := by simp only [Z,map_sub,map_smul,hY,A.Cu,smul_zero,sub_zero]
  have hi : Z s.i = 0 := by
    simp only [Z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h := congrArg L (s.expand Z hi)
  simp only [hZ,zero_smul,map_add,map_zero,map_smul,hj,hk,smul_zero,add_zero] at h
  have h₀ := (mul_eq_zero.mp h).resolve_left s.cp
  simp only [Z,Y,map_sub,map_smul,h₁,h₂,mul_zero,sub_zero,smul_eq_mul] at h₀
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left s.ui)).resolve_left A.Cv

def P := s.dir s.j
def Q := s.dir s.k
def a := A.D s.P s.P
def b := A.D s.P s.Q
def g := A.D s.Q s.Q

theorem binary_kernel (x y : ℤ)
    (h₁ : x*s.a + y*s.b = 0) (h₂ : x*s.b + y*s.g = 0) :
    x = 0 ∧ y = 0 := by
  let z := x • s.P + y • s.Q
  have hi : z s.i = 0 := by
    simp only [z,P,Q,Pi.add_apply,Pi.smul_apply,s.dir_i _ s.ij,s.dir_i _ s.ik,
      smul_zero,add_zero]
  have hc : A.C z = 0 := by
    simp only [z,P,Q,map_add,map_smul,dir_kernel,smul_zero,add_zero]
  have hz : z = 0 := by
    apply s.radical z hi hc
    apply s.linear_zero (A.D z) ((A.symm z A.u).trans (A.Du z)) ((A.symm z A.v).trans (A.Dv z))
    · change A.D z s.P = 0
      simp only [z,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        A.symm s.Q s.P]
      exact h₁
    · change A.D z s.Q = 0
      simp only [z,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      exact h₂
  constructor
  · have h := congrFun hz s.j
    simp [z,P,Q,dir,s.jk,s.jp] at h
    exact h.resolve_right s.cp
  · have h := congrFun hz s.k
    simp [z,P,Q,dir,s.jk.symm,s.kp] at h
    exact h.resolve_right s.cp

theorem nondegenerate : s.a*s.g - s.b^2 ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂⟩ := s.binary_kernel s.g (-s.b)
    (by linear_combination he) (by ring)
  have hb := neg_eq_zero.mp h₂
  have h := s.binary_kernel 0 1 (by rw [hb]; ring) (by rw [hb,h₁]; ring)
  exact one_ne_zero h.2

end Chart
end Frame
end TwoMarked.Incidence.Gram

