import WhiteRegionCentralCertificate
import JointCone
import WhiteRegionReflection

open WithLp
open scoped RealInnerProductSpace

noncomputable section
namespace WhiteRegion

private def diskHeight : ℝ := 999 / 1000

def witnessDisk : Set QState := {ρ | stateVector ρ 1 = diskHeight}

private theorem disk_test (x z : ℝ) (h : x^2+diskHeight^2+z^2 ≤ 1) :
    ∃ ρ ∈ witnessDisk, stateVector ρ = toLp 2 ![x, diskHeight, z] := by
  let v : V := toLp 2 ![x, diskHeight, z]
  have hn : ‖v‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [norm_sq, v, PiLp.toLp_apply] using h
  let ρ := stateOfVector v hn
  have hρ : stateVector ρ = v := stateOfVector_inverse v hn
  refine ⟨ρ, ?_, hρ⟩
  exact congrArg (fun y : V => y 1) hρ

private theorem disk_coefficients (a b : ℝ) (u v : V)
    (h : ∀ ρ ∈ witnessDisk,
      a+inner ℝ (stateVector ρ) u = b+inner ℝ (stateVector ρ) v) :
    u 0 = v 0 ∧ u 2 = v 2 ∧ a+diskHeight*u 1 = b+diskHeight*v 1 := by
  obtain ⟨ρ₀, hρ₀, e₀⟩ := disk_test 0 0 (by norm_num [diskHeight])
  obtain ⟨ρ₁, hρ₁, e₁⟩ := disk_test (1/1000) 0 (by norm_num [diskHeight])
  obtain ⟨ρ₂, hρ₂, e₂⟩ := disk_test 0 (1/1000) (by norm_num [diskHeight])
  have H₀ := h ρ₀ hρ₀
  have H₁ := h ρ₁ hρ₁
  have H₂ := h ρ₂ hρ₂
  rw [e₀] at H₀
  rw [e₁] at H₁
  rw [e₂] at H₂
  simp [inner_coord] at H₀ H₁ H₂
  exact ⟨by linarith only [H₀,H₁], by linarith only [H₀,H₂], H₀⟩

theorem sharp_witnessDisk : compatible witnessDisk sharp := by
  apply (compatible_iff_coneJoint _ _).mpr
  let p : Fin 2 → ℝ := ![(1+diskHeight)/4, (1-diskHeight)/4]
  let c : Fin 2 → Fin 2 → ℝ := fun _ j => p j
  let u : Fin 2 → Fin 2 → V := fun i j =>
    toLp 2 ![if i=0 then p j else -p j, 0, 0]
  refine ⟨c,u,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num [c,p,diskHeight])).mp <;>
      norm_num [norm_sq,u,c,p,diskHeight,PiLp.toLp_apply]
  · norm_num [c,p,diskHeight]
  · ext k
    fin_cases k <;> norm_num [u,p,diskHeight,PiLp.toLp_apply]
  · intro ρ hρ i a
    change stateVector ρ 1 = diskHeight at hρ
    fin_cases i <;> fin_cases a <;>
      simp [c,u,p,sharp,inner_coord,hρ,diskHeight] <;> ring

theorem tilted_not_witnessDisk :
    ¬ compatible witnessDisk (tilt (99/125) witnessAngle) := by
  intro h
  obtain ⟨c,u,hcone,hc,hu,hmarg⟩ := (compatible_iff_coneJoint _ _).mp h
  let t : ℝ := 99/125
  let s : ℝ := 3/5
  let k : ℝ := 4/5
  have hrow (ρ : QState) (hρ : ρ ∈ witnessDisk) :
      c 0 0+c 0 1+inner ℝ (stateVector ρ) (u 0 0+u 0 1) =
        1/2+inner ℝ (stateVector ρ) (toLp 2 ![t/2,0,0]) := by
    have he := hmarg ρ hρ 0 0
    simp [tilt,t,inner_coord] at he ⊢
    ring_nf at he ⊢
    exact he
  have hcol (ρ : QState) (hρ : ρ ∈ witnessDisk) :
      c 0 0+c 1 0+inner ℝ (stateVector ρ) (u 0 0+u 1 0) =
        1/2+inner ℝ (stateVector ρ) (toLp 2 ![0,t*k/2,t*s/2]) := by
    have he := hmarg ρ hρ 1 0
    simp [tilt,t,s,k,witness_cos,witness_sin,inner_coord] at he ⊢
    ring_nf at he ⊢
    exact he
  have hrowX := (disk_coefficients _ _ _ _ hrow).1
  obtain ⟨_, hcolZ, hcolMass⟩ := disk_coefficients _ _ _ _ hcol
  simp only [PiLp.add_apply] at hrowX hcolZ hcolMass
  change u 0 0 0+u 0 1 0 = t/2 at hrowX
  change u 0 0 2+u 1 0 2 = t*s/2 at hcolZ
  change c 0 0+c 1 0+diskHeight*(u 0 0 1+u 1 0 1) =
    1/2+diskHeight*(t*k/2) at hcolMass
  have hu_coord (i : Fin 3) :
      u 0 0 i+u 0 1 i+u 1 0 i+u 1 1 i = 0 := by
    simpa only [PiLp.add_apply, PiLp.zero_apply] using congrArg (fun v : V => v i) hu
  let a := 2*(u 0 0 0-u 1 0 0)
  let b := 2*(u 0 1 0-u 1 1 0)
  let hY := 2*(u 0 0 1+u 1 0 1)
  let m := 2*(c 0 0+c 1 0)
  let n := 2*(c 0 1+c 1 1)
  let δ := m-1
  have ha : a^2+hY^2+(t*s)^2 ≤ m^2 := by
    have he := reflected_column_bound (u 0 0) (u 1 0) (c 0 0) (c 1 0)
      (hcone 0 0) (hcone 1 0)
    rw [hcolZ] at he
    change a^2+hY^2+(2*(t*s/2))^2 ≤ m^2 at he
    rw [show 2*(t*s/2) = t*s by ring] at he
    exact he
  have hy : 2*(u 0 1 1+u 1 1 1) = -hY := by
    change _ = -(2*(u 0 0 1+u 1 0 1))
    linarith only [hu_coord 1]
  have hz : 2*(u 0 1 2+u 1 1 2) = -(t*s) := by
    have hsplit : u 0 1 2+u 1 1 2 = -(u 0 0 2+u 1 0 2) := by
      linarith only [hu_coord 2]
    rw [hsplit, hcolZ]
    ring
  have hb : b^2+hY^2+(t*s)^2 ≤ n^2 := by
    have he := reflected_column_bound (u 0 1) (u 1 1) (c 0 1) (c 1 1)
      (hcone 0 1) (hcone 1 1)
    simpa only [b,n,hy,hz,neg_sq] using he
  have hm : 0 ≤ m := by
    have h₀ := (norm_nonneg _).trans (hcone 0 0)
    have h₁ := (norm_nonneg _).trans (hcone 1 0)
    dsimp [m]
    positivity
  have hn : 0 ≤ n := by
    have h₀ := (norm_nonneg _).trans (hcone 0 1)
    have h₁ := (norm_nonneg _).trans (hcone 1 1)
    dsimp [n]
    positivity
  have hδ : δ = diskHeight*(t*k-hY) := by
    dsimp only [δ,m,hY]
    linear_combination 2*hcolMass
  have hab : a+b = 2*t := by
    have hsplit : u 1 0 0+u 1 1 0 = -(u 0 0 0+u 0 1 0) := by
      linarith only [hu_coord 0]
    calc
      a+b = 2*((u 0 0 0+u 0 1 0)-(u 1 0 0+u 1 1 0)) := by
        dsimp only [a,b]
        ring
      _ = 2*t := by rw [hsplit, hrowX]; ring
  have hmn : n = 1-δ := by
    dsimp only [n,δ,m]
    linarith only [hc]
  exact no_reflected_witness a b hY δ m n hm hn (by dsimp [δ]; ring) hmn hδ hab ha hb

end WhiteRegion
