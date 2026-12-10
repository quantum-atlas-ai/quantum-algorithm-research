import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOrthogonal
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Strict literal-type consumers of the same full-register evolution. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.Consumers
open Matrix Qatlib TrotterConnectedIsingResearch
open scoped BigOperators Matrix.Norms.L2Operator

/-- Full finite-time matrix equation, without the MajoranaAction wrapper. -/
theorem finite_time_literal (n : ℕ) (K : SingleParticle n)
    (hK : ∀ p q, K p q = -K q p) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    NormedSpace.exp (t • rho K) * (∑ p, v p • majorana p) *
        NormedSpace.exp (-(t • rho K)) =
      ∑ p, (∑ q, NormedSpace.exp (t • K) p q * v q) • majorana p :=
  exp_rho_conjugates_combination K hK v t

/-- The raw recursive word, rather than a regrouped spin surrogate. -/
theorem actual_word_literal (n k : ℕ) (t : ℝ) (r : ℕ) (v : MajoranaIndex n → ℝ) :
    (recursiveSuzukiWord (isingGenerators n) k t r).prod *
        (∑ p, v p • majorana p) *
          ((recursiveSuzukiWord (isingGenerators n) k t r).prod)ᴴ =
      ∑ p, (∑ q, (singleParticleSuzukiWord n k t r).prod p q * v q) • majorana p :=
  ising_suzuki_action n k t r v

/-- Literal relative-error conjugation and SO conditions on the very same word. -/
theorem relative_word_literal (n k : ℕ) (t : ℝ) (r : ℕ) (v : MajoranaIndex n → ℝ) :
    relativeSpinWord n k t r * (∑ p, v p • majorana p) *
        (relativeSpinWord n k t r)ᴴ =
      ∑ p, (∑ q, relativeRealWord n k t r p q * v q) • majorana p :=
  ising_relative_action n k t r v

theorem relative_real_group_literal (n k : ℕ) (t : ℝ) (r : ℕ) :
    (relativeRealWord n k t r)ᵀ * relativeRealWord n k t r = 1 ∧
    relativeRealWord n k t r * (relativeRealWord n k t r)ᵀ = 1 ∧
    (relativeRealWord n k t r).det = 1 :=
  ising_relative_specialOrthogonal n k t r

theorem actual_error_and_visits (n : ℕ) (t : ℝ) (r : ℕ) :
    ‖relativeSpinWord n 1 t r - 1‖ =
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ∧
    (singleParticleSuzukiWord n 1 t r).length = 10*(2*n-1)*r :=
  ⟨ising_relative_error_norm n 1 t r, real_fourth_order_visits n t r⟩

/-- The field/bond orientation is observably noncommutative at the first bond. -/
theorem two_site_orientation :
    (fieldMatrix 2 * bondMatrix 2 - bondMatrix 2 * fieldMatrix 2)
      ((0 : Fin 2), false) ((1 : Fin 2), false) = 4 := by
  norm_num [fieldMatrix, bondMatrix, plane, edgeLeft, edgeRight,
    Matrix.mul_apply, Matrix.sub_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one]

/-- No test mistakes faithful real coefficients for a unique spin lift. -/
theorem spin_sign_not_resolved (n : ℕ) :
    MajoranaAction (1 : Register n) (1 : SingleParticle n) ∧
    MajoranaAction (-1 : Register n) (1 : SingleParticle n) ∧
    (-1 : Register n) ≠ 1 := by
  refine ⟨majorana_action_one n,
    (majorana_action_neg_iff (1 : Register n) (1 : SingleParticle n)).mpr
      (majorana_action_one n), ?_⟩
  intro h
  have he := congrArg (fun M : Register n => M (fun _ => 0) (fun _ => 0)) h
  norm_num at he

/-- Empty-chain and zero-repetition ledgers retain the source conventions. -/
theorem empty_ledger_boundaries (n k : ℕ) (t : ℝ) (r : ℕ) :
    singleParticleSuzukiWord 0 k t r = [] ∧ singleParticleSuzukiWord n k t 0 = [] := by
  have hnil : realSuzukiGenerators (singleParticleGenerators 0) k = [] := by
    induction k with
    | zero => simp [realSuzukiGenerators, singleParticleGenerators]
    | succ k ih => simp only [realSuzukiGenerators, ih, List.map_nil, List.nil_append]
  simp [singleParticleSuzukiWord, hnil]

#print axioms finite_time_literal
#print axioms actual_word_literal
#print axioms relative_word_literal
#print axioms relative_real_group_literal
#print axioms actual_error_and_visits
#print axioms two_site_orientation
#print axioms spin_sign_not_resolved
#print axioms empty_ledger_boundaries

end TrotterConnectedIsingResearch.Consumers
