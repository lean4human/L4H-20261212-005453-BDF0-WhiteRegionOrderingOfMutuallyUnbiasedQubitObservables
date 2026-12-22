import ConeCoordinates

open Matrix WithLp
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

lemma state_trace_coord (ρ : QState) : (coord ρ.val).1=1/2 := by
  have he := mat_decompose ρ.val ρ.property.1.isHermitian
  have ht := congrArg Matrix.trace he
  rw [ρ.property.2] at ht
  have h := congrArg Complex.re ht
  simp [mat,trace_herm] at h
  linarith

lemma stateVector_norm (ρ : QState) : ‖stateVector ρ‖≤1 := by
  have hs : (mat (coord ρ.val).1 (vcoord ρ.val)).PosSemidef := by
    rw [mat_decompose ρ.val ρ.property.1.isHermitian]; exact ρ.property.1
  have h := (mat_psd _ _).1 hs
  rw [state_trace_coord] at h
  unfold stateVector
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num only [Nat.cast_ofNat]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  linarith

lemma mat_coord (a : ℝ) (v : V) : vcoord (mat a v)=v := by
  ext i
  fin_cases i <;> simp [vcoord,mat,herm,coord,Complex.mul_re,Complex.mul_im]

def stateOfVector (v : V) (hv : ‖v‖≤1) : QState :=
  ⟨mat (1/2) ((1/2:ℝ) • v), (mat_psd _ _).2 (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    linarith), by rw [mat,trace_herm]; norm_num⟩

lemma stateOfVector_inverse (v : V) (hv : ‖v‖≤1) : stateVector (stateOfVector v hv)=v := by
  unfold stateVector stateOfVector
  dsimp only
  rw [mat_coord]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num only [Nat.cast_ofNat]
  rw [smul_smul]
  norm_num

lemma stateVector_injective : Function.Injective stateVector := by
  intro ρ σ h
  apply Subtype.ext
  have heρ := mat_decompose ρ.val ρ.property.1.isHermitian
  have heσ := mat_decompose σ.val σ.property.1.isHermitian
  rw [state_trace_coord] at heρ heσ
  rw [← heρ,← heσ]
  have hv : vcoord ρ.val=vcoord σ.val := by
    unfold stateVector at h
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at h
    norm_num only [Nat.cast_ofNat] at h
    exact (smul_right_injective V (by norm_num : (2:ℝ)≠0)) h
  rw [hv]

end WhiteRegion
