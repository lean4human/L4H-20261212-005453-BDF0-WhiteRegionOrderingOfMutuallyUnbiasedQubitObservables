import ConeCoordinates

open Matrix WithLp
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

def observableEffect (v : V) (a : Fin 2) : Q :=
  mat (1/2) ((if a=0 then (1/2:ℝ) else -1/2) • v)

def marg (G : Fin 2 → Fin 2 → Q) (i a : Fin 2) : Q :=
  if i=0 then G a 0+G a 1 else G 0 a+G 1 a

def compatible (S : Set QState) (v : Fin 2 → V) : Prop :=
  ∃ G : Fin 2 → Fin 2 → Q, (∀ i j, (G i j).PosSemidef) ∧
  G 0 0+G 0 1+G 1 0+G 1 1=1 ∧
  ∀ ρ∈S,∀ i a, Matrix.trace (ρ.val*marg G i a)=Matrix.trace (ρ.val*observableEffect (v i) a)

def sharp : Fin 2 → V := ![toLp 2 ![1,0,0],toLp 2 ![0,1,0]]

def tilt (t θ : ℝ) : Fin 2 → V := ![toLp 2 ![t,0,0],toLp 2 ![0,t*Real.cos θ,t*Real.sin θ]]

def centralOrder (t θ : ℝ) : Prop :=
  ∀ nx ny nz : ℝ, nx^2+ny^2+nz^2=1 →
    2/(ny^2+1)-1≤1-ny^2-nz^2 →
      2/(t^2*(ny*Real.cos θ+nz*Real.sin θ)^2+1)-1/t^2≤1-ny^2-nz^2

lemma observableEffect_eq (x y z : ℝ) (a : Fin 2) :
    observableEffect (toLp 2 ![x,y,z]) a =
    (1/2:ℂ) • ((1:Q)+(if a=0 then (1:ℂ) else -1) •
      Matrix.of (fun i j => if i=j then if i=0 then (z:ℂ) else -(z:ℂ)
       else if i=0 then (x:ℂ)-(y:ℂ)*Complex.I else (x:ℂ)+(y:ℂ)*Complex.I)) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [observableEffect,mat,herm] <;> ring

end WhiteRegion
