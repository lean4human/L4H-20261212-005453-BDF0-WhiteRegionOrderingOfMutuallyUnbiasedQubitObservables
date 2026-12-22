import StateBall

open WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace WhiteRegion

private def reflectFirst (u : V) : V := toLp 2 ![-u 0, u 1, u 2]

@[simp] private theorem reflectFirst_x (u : V) : reflectFirst u 0 = -u 0 := rfl
@[simp] private theorem reflectFirst_y (u : V) : reflectFirst u 1 = u 1 := rfl
@[simp] private theorem reflectFirst_z (u : V) : reflectFirst u 2 = u 2 := rfl

private theorem reflectFirst_norm (u : V) : ‖reflectFirst u‖ = ‖u‖ := by
  have h : ‖reflectFirst u‖^2 = ‖u‖^2 := by
    simp only [norm_sq, reflectFirst_x, reflectFirst_y, reflectFirst_z, neg_sq]
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

/-- Positivity of the sum of the first cell and the reflected second cell.
The factor two gives the coordinates used in the two signed-outcome inequalities. -/
theorem reflected_column_bound (u v : V) (a b : ℝ) (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    (2*(u 0-v 0))^2 + (2*(u 1+v 1))^2 + (2*(u 2+v 2))^2 ≤ (2*(a+b))^2 := by
  have hab : 0 ≤ a+b := add_nonneg ((norm_nonneg _).trans hu) ((norm_nonneg _).trans hv)
  have hnorm : ‖u+reflectFirst v‖ ≤ a+b := by
    exact (norm_add_le _ _).trans
      (add_le_add hu (by simpa only [reflectFirst_norm] using hv))
  have hsq := (sq_le_sq₀ (norm_nonneg _) hab).mpr hnorm
  simp only [norm_sq, PiLp.add_apply, reflectFirst_x, reflectFirst_y, reflectFirst_z,
    ← sub_eq_add_neg] at hsq
  nlinarith only [hsq]

/-- The two cone inequalities imply a single quadratic inequality by taking
their weighted sum with weights t²−δ and t²+δ. -/
theorem weighted_reflected_bound {t δ d w : ℝ}
    (hleft : -t^2 ≤ δ) (hright : δ ≤ t^2)
    (hp : (t+d)^2+w ≤ (1+δ)^2) (hm : (t-d)^2+w ≤ (1-δ)^2) :
    t^2*w + (1-t^2)*δ^2 ≤ t^2*(1-t^2) := by
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ t^2-δ by linarith)
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ t^2+δ by linarith)
  nlinarith only [hp', hm', sq_nonneg (t*d-δ)]

/-- Scalar obstruction for the rational tilted witness at offset 999/1000. -/
theorem no_reflected_witness (a b h δ m n : ℝ)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hpos : m = 1+δ) (hneg : n = 1-δ)
    (hδ : δ = (999/1000)*((99/125)*(4/5)-h))
    (hab : a+b = 2*(99/125))
    (ha : a^2+h^2+((99/125)*(3/5))^2 ≤ m^2)
    (hb : b^2+h^2+((99/125)*(3/5))^2 ≤ n^2) : False := by
  let t : ℝ := 99/125
  let s : ℝ := 3/5
  let c : ℝ := 4/5
  let r : ℝ := 999/1000
  change δ = r*(t*c-h) at hδ
  change a+b = 2*t at hab
  change a^2+h^2+(t*s)^2 ≤ m^2 at ha
  change b^2+h^2+(t*s)^2 ≤ n^2 at hb
  have hts : 0 ≤ t*s := by norm_num [t, s]
  have hmts := (sq_le_sq₀ hts hm).mp
    (show (t*s)^2 ≤ m^2 by nlinarith only [ha, sq_nonneg a, sq_nonneg h])
  have hnts := (sq_le_sq₀ hts hn).mp
    (show (t*s)^2 ≤ n^2 by nlinarith only [hb, sq_nonneg b, sq_nonneg h])
  have hgap : 1-t*s < t^2 := by norm_num [t, s]
  have hδ₀ : -t^2 ≤ δ := by linarith only [hmts, hpos, hgap]
  have hδ₁ : δ ≤ t^2 := by linarith only [hnts, hneg, hgap]
  let d := a-t
  have ha' : t+d = a := by dsimp [d]; ring
  have hb' : t-d = b := by dsimp [d]; linarith only [hab]
  have hq := weighted_reflected_bound hδ₀ hδ₁
    (show (t+d)^2+(h^2+(t*s)^2) ≤ (1+δ)^2 by
      rw [ha', ← hpos]
      linarith only [ha])
    (show (t-d)^2+(h^2+(t*s)^2) ≤ (1-δ)^2 by
      rw [hb', ← hneg]
      linarith only [hb])
  rw [hδ] at hq
  let p := t^2
  let q := (1-t^2)*r^2
  have hpq : 0 < p+q := by norm_num [p, q, t, r]
  have hidentity :
      p*(h^2+(t*s)^2)+(1-t^2)*(r*(t*c-h))^2 =
        (p+q)*(h-q*(t*c)/(p+q))^2 +
          (p*(t*s)^2 + p*q*(t*c)^2/(p+q)) := by
    have hpq' : t^2+(1-t^2)*r^2 ≠ 0 := hpq.ne'
    dsimp [p, q]
    field_simp [hpq']
    all_goals ring
  have hval : p*(1-t^2) < p*(t*s)^2+p*q*(t*c)^2/(p+q) := by
    norm_num [p, q, t, s, c, r]
  have hnonneg := mul_nonneg hpq.le (sq_nonneg (h-q*(t*c)/(p+q)))
  change p*(h^2+(t*s)^2)+(1-t^2)*(r*(t*c-h))^2 ≤ p*(1-t^2) at hq
  rw [hidentity] at hq
  linarith only [hq, hval, hnonneg]

end WhiteRegion
