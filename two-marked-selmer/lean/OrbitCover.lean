import OrbitRoots
import LocalLiftSoluble

/-! Weighted projective coordinates for a first-slot double cover.
A matrix acts on rows, so pulling back a point goes from the cover
of the transformed hypercube to the original cover. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit.Cover
open QuarticGap

structure Raw (K : Type) where
  row : Fin 2 → K
  value : K

variable {K L : Type} [Field K] [Field L]

def scale (t : K) (p : Raw K) : Raw K := ⟨t • p.row, t^2*p.value⟩

def equiv (p q : Raw K) : Prop := ∃ t : K, t ≠ 0 ∧ p = scale t q

def pull (A : Small K) (p : Raw K) : Raw K := ⟨p.row ᵥ* A,A.det*p.value⟩

def change (φ : K →+* L) (p : Raw K) : Raw L := ⟨fun i => φ (p.row i),φ p.value⟩

def valid (B : Mat K) (p : Raw K) : Prop :=
   p.row ≠ 0 ∧ eval (firstQuartic B) (p.row 0) (p.row 1) = p.value ^ 2

omit [Field K] in
theorem raw_ext {p q : Raw K} (h : p.row = q.row) (he : p.value = q.value) : p = q := by
  cases p
  cases q
  congr

theorem scale_scale (t u : K) (p : Raw K) : scale t (scale u p) = scale (t*u) p := by
  simp only [scale,smul_smul,mul_pow,mul_assoc]

@[simp] theorem scale_one (p : Raw K) : scale 1 p = p := by simp [scale]

@[refl] theorem equiv.refl (p : Raw K) : equiv p p := ⟨1,one_ne_zero,(scale_one p).symm⟩

@[symm] theorem equiv.symm {p q : Raw K} (h : equiv p q) : equiv q p := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t⁻¹,inv_ne_zero ht,by rw [scale_scale,inv_mul_cancel₀ ht,scale_one]⟩

theorem equiv.trans {p q r : Raw K} (h : equiv p q) (h' : equiv q r) : equiv p r := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := h'
  exact ⟨t*u,mul_ne_zero ht hu,scale_scale t u r⟩

theorem pull_mul (A C : Small K) (p : Raw K) : pull (A*C) p = pull C (pull A p) := by
  simp only [pull,det_mul,vecMul_vecMul]
  rw [mul_comm A.det C.det,mul_assoc]

@[simp] theorem pull_one (p : Raw K) : pull 1 p = p := by simp [pull]

theorem pull_smul (A : Small K) (p : Raw K) (t : K) :
    pull (t • A) p = scale t (pull A p) := by
  simp only [pull,vecMul_smul,det_smul,Fintype.card_fin,scale,mul_assoc]

theorem equiv.pull_by {p q : Raw K} (h : equiv p q) (A : Small K) :
    equiv (pull A p) (pull A q) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht,by simp only [scale,pull,smul_vecMul,mul_left_comm]⟩

theorem equiv.map {p q : Raw K} (h : equiv p q) (φ : K →+* L) :
    equiv (change φ p) (change φ q) := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨φ t,(map_ne_zero φ).mpr ht,raw_ext ?_ ?_⟩
  · funext i
    exact map_mul φ _ _
  simp only [change,scale,map_mul,map_pow]

theorem change_pull (φ : K →+* L) (A : Small K) (p : Raw K) :
    change φ (pull A p) = pull (φ.mapMatrix A) (change φ p) := by
  apply raw_ext
  · funext i
    simp [change,pull,vecMul,dotProduct,Fin.sum_univ_two]
  simp only [change,pull,map_mul,RingHom.map_det]

theorem equiv.pull_cancel {p q : Raw K} {A : Small K} (h : equiv (pull A p) (pull A q))
    (ha : IsUnit A.det) : equiv p q := by
  simpa only [← pull_mul,Matrix.mul_nonsing_inv _ ha,pull_one] using h.pull_by A⁻¹

theorem pull_project {g h : G' K} (he : project g = project h) (p : Raw K) :
    equiv (pull (g.val 0) p) (pull (h.val 0) p) := by
  obtain ⟨c,hc,hs⟩ := (project_eq _ _).mp he
  have ht : ∏ i, c i ≠ 0 := hc.symm ▸ one_ne_zero
  rw [hs,pull_smul]
  exact ⟨c 0,Finset.prod_ne_zero_iff.mp ht _ (Finset.mem_univ _),rfl⟩

end TwoMarked.Orbit.Cover
