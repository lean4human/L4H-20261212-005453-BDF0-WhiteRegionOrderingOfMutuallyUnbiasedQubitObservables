import RestrictedJoint

open Matrix WithLp
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

lemma sharp_normal_polynomial (x y z : ℝ) (hn : x^2+y^2+z^2=1) :
    2/(y^2+1)-1≤1-y^2-z^2 ↔ z^2≤x^2*y^2 := by
  have hpos : 0<y^2+1 := by positivity
  rw [sub_le_iff_le_add,div_le_iff₀ hpos]
  have hx : 1-y^2-z^2=x^2 := by linarith
  rw [hx]
  constructor <;> intro h <;> nlinarith

lemma tilted_normal_polynomial (x y z t θ : ℝ) (hn : x^2+y^2+z^2=1) (ht : 0<t) :
    2/(t^2*(y*Real.cos θ+z*Real.sin θ)^2+1)-1/t^2≤1-y^2-z^2 ↔
    2*t^2≤(1+t^2*x^2)*(1+t^2*(y*Real.cos θ+z*Real.sin θ)^2) := by
  let q := t^2*(y*Real.cos θ+z*Real.sin θ)^2+1
  have hq : 0<q := by unfold q; positivity
  have ht2 : 0<t^2 := sq_pos_of_pos ht
  change 2/q-1/t^2≤1-y^2-z^2 ↔ _
  rw [sub_le_iff_le_add,div_le_iff₀ hq]
  have hx : 1-y^2-z^2=x^2 := by linarith
  rw [hx]
  have he : (x^2+1/t^2)*q*t^2=(1+t^2*x^2)*(1+t^2*(y*Real.cos θ+z*Real.sin θ)^2) := by
    unfold q
    field_simp
    ring
  rw [← he]
  exact (mul_le_mul_iff_left₀ ht2).symm

lemma central_order_polynomial (t θ : ℝ) (ht : 0<t) : centralOrder t θ ↔
    ∀ x y z : ℝ, x^2+y^2+z^2=1 → z^2≤x^2*y^2 →
      2*t^2≤(1+t^2*x^2)*(1+t^2*(y*Real.cos θ+z*Real.sin θ)^2) := by
  unfold centralOrder
  constructor <;> intro h x y z hn hxy
  · exact (tilted_normal_polynomial x y z t θ hn ht).1 (h x y z hn ((sharp_normal_polynomial x y z hn).2 hxy))
  · exact (tilted_normal_polynomial x y z t θ hn ht).2 (h x y z hn ((sharp_normal_polynomial x y z hn).1 hxy))

end WhiteRegion
