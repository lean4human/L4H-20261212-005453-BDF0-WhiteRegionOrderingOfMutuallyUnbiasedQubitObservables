import Bloch

open Matrix WithLp
open scoped ComplexOrder BigOperators RealInnerProductSpace
noncomputable section
namespace WhiteRegion

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev QState := {ρ : Q // ρ.PosSemidef ∧ Matrix.trace ρ=1}

def mat (a : ℝ) (v : V) : Q := herm a (v 0) (v 1) (v 2)

def vcoord (M : Q) : V := toLp 2 ![(coord M).2.1,(coord M).2.2.1,(coord M).2.2.2]

def stateVector (ρ : QState) : V := 2 • vcoord ρ.val

lemma norm_sq (v : V) : ‖v‖^2=v 0^2+v 1^2+v 2^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]

lemma inner_coord (v w : V) : inner ℝ v w=v 0*w 0+v 1*w 1+v 2*w 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_three,mul_comm]

lemma mat_psd (a : ℝ) (v : V) : (mat a v).PosSemidef ↔ ‖v‖≤a := by
  rw [mat,herm_psd_iff,← norm_sq]
  constructor
  · rintro ⟨ha,h⟩
    nlinarith [norm_nonneg v]
  · intro h
    exact ⟨(norm_nonneg v).trans h,by nlinarith [norm_nonneg v]⟩

lemma mat_add (a b : ℝ) (u v : V) : mat a u + mat b v=mat (a+b) (u+v) := by
  exact herm_add _ _ _ _ _ _ _ _

lemma mat_one : mat 1 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,herm]

lemma mat_zero : mat 0 0=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,herm]

lemma mat_injective {a b : ℝ} {u v : V} (h : mat a u=mat b v) : a=b ∧ u=v := by
  have ht := congrArg Matrix.trace h
  simp only [mat,trace_herm,Complex.ofReal_inj] at ht
  have ha : a=b := by linarith
  refine ⟨ha,?_⟩
  ext i
  fin_cases i
  · have he := congrArg (fun M : Q => (M 0 1).re) h
    simpa [mat,herm,Complex.mul_re] using he
  · have he := congrArg (fun M : Q => (M 0 1).im) h
    have he' : -(u 1)=-(v 1) := by simpa [mat,herm,Complex.mul_im] using he
    exact neg_injective he'
  · have he := congrArg (fun M : Q => (M 0 0).re) h
    have he' : a+u 2=b+v 2 := by simpa [mat,herm] using he
    change u 2=v 2
    linarith

lemma mat_decompose (M : Q) (h : M.IsHermitian) : mat (coord M).1 (vcoord M)=M := by
  exact herm_decompose M h

lemma state_trace_mat (ρ : QState) (a : ℝ) (v : V) :
    Matrix.trace (ρ.val * mat a v)=(a+inner ℝ (stateVector ρ) v:ℝ) := by
  have he := mat_decompose ρ.val ρ.property.1.isHermitian
  have ht := congrArg Matrix.trace he
  rw [ρ.property.2] at ht
  have hc : (coord ρ.val).1=1/2 := by
    have h := congrArg Complex.re ht
    simp [mat,trace_herm] at h
    linarith
  rw [← he]
  unfold mat
  rw [herm_trace_mul,inner_coord,stateVector,hc]
  congr 1
  simp
  ring

end WhiteRegion
