import Target
import WhiteRegionDisproof

open WhiteRegion Matrix WithLp
open scoped ComplexOrder BigOperators RealInnerProductSpace

theorem WhiteRegion.frozen_equiv : wishpool_target_prop ↔
  ∀ t θ : ℝ, 1/Real.sqrt 2<t → t≤1 → 0≤θ → θ≤Real.pi/2 →
    Real.cos θ < 1/t-1+Real.sqrt (2-1/t^2) → centralOrder t θ →
    ∀ S : Set QState,compatible S sharp → compatible S (tilt t θ) := by
  unfold wishpool_target_prop
  dsimp only
  have hpair (i a : Fin 2) : observableEffect (sharp i) a =
    (if i=0 then observableEffect (toLp 2 ![1,0,0]) a else observableEffect (toLp 2 ![0,1,0]) a) := by
    fin_cases i <;> rfl
  have htilt (t θ : ℝ) (i a : Fin 2) : observableEffect (tilt t θ i) a =
    (if i=0 then observableEffect (toLp 2 ![t,0,0]) a else observableEffect (toLp 2 ![0,t*Real.cos θ,t*Real.sin θ]) a) := by
    fin_cases i <;> rfl
  simp only [compatible,marg,centralOrder,hpair,htilt,observableEffect_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hparam := (WhiteRegion.frozen_equiv.mp h)
    (99/125) WhiteRegion.witnessAngle WhiteRegion.witness_lower_t (by norm_num)
    (Real.arctan_pos.mpr (by norm_num : (0:ℝ)<3/4)).le
    (Real.arctan_lt_pi_div_two _).le WhiteRegion.witness_outside_blue
    WhiteRegion.witness_central
  exact WhiteRegion.tilted_not_witnessDisk (hparam _ WhiteRegion.sharp_witnessDisk)
