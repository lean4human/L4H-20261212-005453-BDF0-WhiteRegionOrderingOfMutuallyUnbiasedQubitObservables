import CentralOneVariable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
namespace WhiteRegion

noncomputable def witnessAngle : ℝ := Real.arctan (3 / 4)

theorem witness_cos : Real.cos witnessAngle = 4 / 5 := by
  have h : Real.sqrt (1 + (3 / 4 : ℝ)^2) = 5 / 4 := by
    rw [show 1 + (3 / 4 : ℝ)^2 = (5 / 4 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (5 / 4 : ℝ))]
  rw [witnessAngle, Real.cos_arctan, h]
  norm_num

theorem witness_sin : Real.sin witnessAngle = 3 / 5 := by
  have h : Real.sqrt (1 + (3 / 4 : ℝ)^2) = 5 / 4 := by
    rw [show 1 + (3 / 4 : ℝ)^2 = (5 / 4 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (5 / 4 : ℝ))]
  rw [witnessAngle, Real.sin_arctan, h]
  norm_num

def centralNumerator (x : ℝ) : ℝ :=
  (15625 + 9801 * x^2) *
    (25 * 15625 * (1 + x^2) + 9801 * (1 - x^2) * (4 - 3*x)^2) -
    50 * 9801 * 15625 * (1 + x^2)

private def lowInterval (u v : ℝ) : ℝ :=
  14011474609375 * v^6 + 61097753906250 * u * v^5 +
    102166573493125 * u^2 * v^4 + 79288191673500 * u^3 * v^3 +
    26381687100825 * u^4 * v^2 + 2514040146490 * u^5 * v +
    284920192739 * u^6

private def highInterval (u v : ℝ) : ℝ :=
  284920192739 * v^6 + 502742671350 * u * v^5 +
    38931811299450 * u^2 * v^4 + 179336609368000 * u^3 * v^3 +
    313908041805000 * u^4 * v^2 + 245009418300000 * u^5 * v +
    71093750000000 * u^6

private theorem lowInterval_identity (x : ℝ) :
    1000000 * centralNumerator x = lowInterval (5*x) (2-5*x) := by
  unfold centralNumerator lowInterval
  ring

private theorem highInterval_identity (x : ℝ) :
    11390625 * centralNumerator x = highInterval (5*x-2) (5-5*x) := by
  unfold centralNumerator highInterval
  ring

theorem centralNumerator_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ centralNumerator x := by
  by_cases hcut : x ≤ 2 / 5
  · have hu : 0 ≤ 5*x := by positivity
    have hv : 0 ≤ 2-5*x := by linarith
    have h : 0 ≤ lowInterval (5*x) (2-5*x) := by
      unfold lowInterval
      positivity
    rw [← lowInterval_identity] at h
    exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 1000000)).mp h
  · have hu : 0 ≤ 5*x-2 := by linarith [le_of_not_ge hcut]
    have hv : 0 ≤ 5-5*x := by linarith
    have h : 0 ≤ highInterval (5*x-2) (5-5*x) := by
      unfold highInterval
      positivity
    rw [← highInterval_identity] at h
    exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 11390625)).mp h

theorem witness_central : centralOrder (99 / 125) witnessAngle := by
  apply central_one_variable_suffices _ _ (by norm_num)
    (by rw [witness_cos]; norm_num) (by rw [witness_sin]; norm_num)
  intro x hx hx1
  unfold worstTiltSq
  rw [witness_cos, witness_sin, max_eq_right (by linarith : 0 ≤ (4/5:ℝ)-x*(3/5))]
  have hden : 0 < 25 * (15625:ℝ)^2 * (1+x^2) := by positivity
  have he :
      ((1+(99/125:ℝ)^2*x^2) *
        (1+(99/125:ℝ)^2*((1-x^2)/(1+x^2)*((4/5:ℝ)-x*(3/5))^2)) -
        2*(99/125:ℝ)^2) * (25*(15625:ℝ)^2*(1+x^2)) = centralNumerator x := by
    unfold centralNumerator
    have h1 : (1:ℝ)+x^2 ≠ 0 := by positivity
    field_simp [h1]
    all_goals ring
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_right hden).mp
  rw [he]
  exact centralNumerator_nonneg x hx hx1

theorem witness_lower_t : 1 / Real.sqrt 2 < (99 / 125 : ℝ) := by
  have hroot : 0 < Real.sqrt (2 : ℝ) := by positivity
  apply (div_lt_iff₀ hroot).mpr
  apply (sq_lt_sq₀ zero_le_one (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem witness_outside_blue :
    Real.cos witnessAngle < 1/(99/125:ℝ)-1+Real.sqrt (2-1/(99/125:ℝ)^2) := by
  rw [witness_cos]
  let y : ℝ := 2 - 1 / (99 / 125 : ℝ)^2
  have hy : 0 ≤ y := by dsimp [y]; norm_num
  have hpos : 0 ≤ (4/5:ℝ) - (1/(99/125:ℝ)-1) := by norm_num
  have hsq : ((4/5:ℝ) - (1/(99/125:ℝ)-1))^2 < (Real.sqrt y)^2 := by
    rw [Real.sq_sqrt hy]
    dsimp [y]
    norm_num
  have h := (sq_lt_sq₀ hpos (Real.sqrt_nonneg y)).mp hsq
  change (4/5:ℝ) < 1/(99/125:ℝ)-1+Real.sqrt y
  linarith

end WhiteRegion
