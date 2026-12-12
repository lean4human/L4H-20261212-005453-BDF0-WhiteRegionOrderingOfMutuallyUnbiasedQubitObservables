import Mathlib

open scoped ComplexOrder

def wishpool_target_prop : Prop :=
  let QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
  let QubitState := {ρ : QubitMatrix // ρ.PosSemidef ∧ Matrix.trace ρ = 1}
  let effect := fun (x y z : ℝ) (outcome : Fin 2) =>
    let sign : ℂ := if outcome = 0 then 1 else -1
    let pauli : QubitMatrix := Matrix.of (fun i j =>
      if i = j then
        if i = 0 then (z : ℂ) else -(z : ℂ)
      else if i = 0 then
        (x : ℂ) - (y : ℂ) * Complex.I
      else
        (x : ℂ) + (y : ℂ) * Complex.I)
    (1 / 2 : ℂ) • ((1 : QubitMatrix) + sign • pauli)
  let compatibleOn := fun (S : Set QubitState) (observable : Fin 2 → Fin 2 → QubitMatrix) =>
    ∃ G : Fin 2 → Fin 2 → QubitMatrix,
      (∀ a b : Fin 2, (G a b).PosSemidef) ∧
      G 0 0 + G 0 1 + G 1 0 + G 1 1 = 1 ∧
      ∀ (ρ : QubitState), ρ ∈ S → ∀ i outcome : Fin 2,
        let marginal := if i = 0 then
          G outcome 0 + G outcome 1
        else
          G 0 outcome + G 1 outcome
        Matrix.trace (ρ.val * marginal) = Matrix.trace (ρ.val * observable i outcome)
  let sharpPair := fun (i outcome : Fin 2) =>
    if i = 0 then effect 1 0 0 outcome else effect 0 1 0 outcome
  let rotatedPair := fun (t θ : ℝ) (i outcome : Fin 2) =>
    if i = 0 then effect t 0 0 outcome
    else effect 0 (t * Real.cos θ) (t * Real.sin θ) outcome
  let centralOrder := fun (t θ : ℝ) =>
    ∀ nx ny nz : ℝ, nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 →
      let normalXSquare := 1 - ny ^ 2 - nz ^ 2
      let tiltedComponent := ny * Real.cos θ + nz * Real.sin θ
      2 / (ny ^ 2 + 1) - 1 ≤ normalXSquare →
      2 / (t ^ 2 * tiltedComponent ^ 2 + 1) - 1 / t ^ 2 ≤ normalXSquare
  ∀ t θ : ℝ, 1 / Real.sqrt 2 < t → t ≤ 1 → 0 ≤ θ → θ ≤ Real.pi / 2 →
    Real.cos θ < 1 / t - 1 + Real.sqrt (2 - 1 / t ^ 2) →
    centralOrder t θ →
    ∀ S : Set QubitState, compatibleOn S sharpPair → compatibleOn S (rotatedPair t θ)
