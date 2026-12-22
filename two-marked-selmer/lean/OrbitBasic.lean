import Mathlib

/-! Four-slot arrays, flattened in lexicographic order on 12 | 34.
A group transformation acts on coefficient columns. -/
open Matrix
noncomputable section
namespace TwoMarked.Orbit

abbrev Mat (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev Small (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev Data (K : Type) := K × K × K × K

def hi : Fin 4 → Fin 2 := ![0,0,1,1]
def lo : Fin 4 → Fin 2 := ![0,1,0,1]
def coord : (Fin 2 × Fin 2) ≃ Fin 4 where
  toFun ij := ![![0,1],![2,3]] ij.1 ij.2
  invFun i := (hi i, lo i)
  left_inv := by decide
  right_inv := by decide

section Ring
variable {K : Type} [CommRing K]

def pair (L R : Small K) : Mat K :=
  Matrix.of fun i j => L (hi i) (hi j) * R (lo i) (lo j)

def transform (g : Fin 4 → Small K) (B : Mat K) : Mat K :=
  pair (g 0) (g 1) * B * (pair (g 2) (g 3))ᵀ

def factor (g : Fin 4 → Small K) : K :=
  ((g 0).det * (g 1).det) * ((g 2).det * (g 3).det)

def B0 (a b r s : K) : Mat K :=
  !![1,0,0,-r; 0,-s,r+s,b; 0,0,0,1; 0,1,1,a]

def CQ (a r s x y : K) : Mat K :=
  !![y,0,0,0; 0,0,0,1; 0,-y,-y,r-x; -y,s-x,-r-s-x,-a]

def J : Mat K :=
  !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0]

def gram (B : Mat K) : Mat K := J * Bᵀ * J * B

def dilate (c : K) (A : Data K) : Data K :=
  (c*A.1,c^3*A.2.1,c^2*A.2.2.1,c^2*A.2.2.2)

def curve (a b r s x y : K) : Prop :=
  y^2+(a*x+b)*y=(x-r)*(x-s)*(x-(-r-s))

end Ring

section Field
variable {K : Type} [Field K]

def recover (d : K) (p : Polynomial K) : Data K :=
  let a := -(p.coeff 3)/2
  let r := (a^2-p.coeff 2)/6
  let b := (2*a*r-p.coeff 1)/4
  (a,b,r,(d-r)/2)

def label (B : Mat K) : Data K :=
  recover B.det (gram B).charpoly

end Field
end TwoMarked.Orbit
