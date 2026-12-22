import RestrictedJoint

open Matrix WithLp
open scoped ComplexOrder BigOperators
noncomputable section
namespace WhiteRegion

def coneJoint (S : Set QState) (v : Fin 2 → V) : Prop :=
  ∃ c : Fin 2 → Fin 2 → ℝ, ∃ u : Fin 2 → Fin 2 → V,
    (∀ i j, ‖u i j‖≤c i j) ∧
    c 0 0+c 0 1+c 1 0+c 1 1=1 ∧
    u 0 0+u 0 1+u 1 0+u 1 1=0 ∧
    ∀ ρ∈S, ∀ i a,
    (if i=0 then c a 0+c a 1 + inner ℝ (stateVector ρ) (u a 0+u a 1)
      else c 0 a+c 1 a + inner ℝ (stateVector ρ) (u 0 a+u 1 a)) =
    1/2 + (if a=0 then (1/2:ℝ) else -1/2)*inner ℝ (stateVector ρ) (v i)

theorem compatible_iff_coneJoint (S : Set QState) (v : Fin 2 → V) :
    compatible S v ↔ coneJoint S v := by
  constructor
  · rintro ⟨G,hG,hone,htrace⟩
    let c (i j : Fin 2) := (coord (G i j)).1
    let u (i j : Fin 2) := vcoord (G i j)
    have hmat (i j : Fin 2) : mat (c i j) (u i j)=G i j :=
      mat_decompose (G i j) (hG i j).isHermitian
    have hnorm (i j : Fin 2) : ‖u i j‖≤c i j :=
      (mat_psd _ _).1 (hmat i j ▸ hG i j)
    have hsum : mat (c 0 0+c 0 1+c 1 0+c 1 1) (u 0 0+u 0 1+u 1 0+u 1 1)=mat 1 0 := by
      rw [← mat_add,← mat_add,← mat_add,hmat,hmat,hmat,hmat,hone,mat_one]
    obtain ⟨hc,hu⟩ := mat_injective hsum
    refine ⟨c,u,hnorm,hc,hu,?_⟩
    intro ρ hρ i a
    have he := htrace ρ hρ i a
    unfold marg observableEffect at he
    by_cases hi : i=0
    · rw [ite_eq_left hi] at he
      rw [← hmat a 0,← hmat a 1,mat_add,state_trace_mat,state_trace_mat,inner_smul_right] at he
      rw [ite_eq_left hi]
      exact Complex.ofReal_injective he
    · rw [ite_eq_right hi] at he
      rw [← hmat 0 a,← hmat 1 a,mat_add,state_trace_mat,state_trace_mat,inner_smul_right] at he
      rw [ite_eq_right hi]
      exact Complex.ofReal_injective he
  · rintro ⟨c,u,hcone,hc,hu,htrace⟩
    let G (i j : Fin 2) := mat (c i j) (u i j)
    refine ⟨G,fun i j => (mat_psd _ _).2 (hcone i j),?_,?_⟩
    · unfold G
      rw [mat_add,mat_add,mat_add,hc,hu,mat_one]
    · intro ρ hρ i a
      have he := htrace ρ hρ i a
      unfold marg observableEffect G
      by_cases hi : i=0
      · rw [ite_eq_left hi] at he ⊢
        rw [mat_add,state_trace_mat,state_trace_mat,inner_smul_right]
        exact congrArg Complex.ofReal he
      · rw [ite_eq_right hi] at he ⊢
        rw [mat_add,state_trace_mat,state_trace_mat,inner_smul_right]
        exact congrArg Complex.ofReal he

end WhiteRegion
