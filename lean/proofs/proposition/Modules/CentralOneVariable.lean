import CentralPolynomial

open Matrix WithLp
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

def worstTiltSq (x θ : ℝ) : ℝ :=
  (1-x^2)/(1+x^2)*(max 0 (Real.cos θ-x*Real.sin θ))^2

lemma normal_abs_bounds (x y z : ℝ) (hn : x^2+y^2+z^2=1) (hz : z^2≤x^2*y^2) :
    |z| ≤ |x| *|y| ∧ (1-x^2)/(1+x^2)≤y^2 := by
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    rw [sq_abs,mul_pow,sq_abs,sq_abs]
    exact hz
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

lemma worst_tilt_lower (x y z θ : ℝ) (hn : x^2+y^2+z^2=1) (hz : z^2≤x^2*y^2)
    (hc : 0≤Real.cos θ) (hs : 0≤Real.sin θ) :
    worstTiltSq |x| θ ≤ (y*Real.cos θ+z*Real.sin θ)^2 := by
  obtain ⟨hb,hy⟩ := normal_abs_bounds x y z hn hz
  have hsub : |y| *Real.cos θ-|z| *Real.sin θ≤ |y*Real.cos θ+z*Real.sin θ| := by
    have h := abs_add_le (y*Real.cos θ+z*Real.sin θ) (-(z*Real.sin θ))
    rw [add_neg_cancel_right,abs_neg,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hs] at h
    linarith
  have hraw : |y| *(Real.cos θ-|x| *Real.sin θ)≤ |y*Real.cos θ+z*Real.sin θ| := by
    have h := mul_le_mul_of_nonneg_right hb hs
    nlinarith
  have hbound : |y| *max 0 (Real.cos θ-|x| *Real.sin θ)≤ |y*Real.cos θ+z*Real.sin θ| := by
    by_cases h : 0≤Real.cos θ-|x| *Real.sin θ
    · rwa [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h),mul_zero]
      exact abs_nonneg _
  have hsq := (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (le_max_left _ _)) (abs_nonneg _)).mpr hbound
  rw [mul_pow,sq_abs,sq_abs] at hsq
  unfold worstTiltSq
  rw [sq_abs]
  exact (mul_le_mul_of_nonneg_right hy (sq_nonneg _)).trans hsq

theorem central_one_variable_suffices (t θ : ℝ) (ht : 0<t)
    (hc : 0≤Real.cos θ) (hs : 0≤Real.sin θ)
    (h : ∀ x : ℝ, 0≤x → x≤1 →
      2*t^2≤(1+t^2*x^2)*(1+t^2*worstTiltSq x θ)) :
    centralOrder t θ := by
  rw [central_order_polynomial t θ ht]
  intro x y z hn hz
  have hx : |x| ≤1 := by
    have he : |x|^2≤1^2 := by rw [sq_abs]; nlinarith
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp he
  have h1 := h |x| (abs_nonneg _) hx
  rw [sq_abs] at h1
  have h2 := worst_tilt_lower x y z θ hn hz hc hs
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]) (by positivity))

end WhiteRegion
