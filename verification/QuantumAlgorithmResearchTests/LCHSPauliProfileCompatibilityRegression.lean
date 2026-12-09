import QuantumAlgorithmResearch.LCHSCommutatorScaling.PauliCommutatorProfile
import QuantumAlgorithmResearch.LCHSCommutatorScaling.AmplifiedMPFBlock
set_option backward.isDefEq.respectTransparency false
open QuantumAlgorithmResearch.LCHSCommutatorScaling

/-! Both original argument orders remain usable in one environment. -/
example (a ω z : ℝ) (r : ℕ) :
    pauliProfileEvenCommutatorSum a ω z r = pauliEvenCommutatorSum r ω a z :=
  pauliProfileEvenCommutatorSum_eq_model a ω z r

example (a ω z : ℝ) (r : ℕ) :
    pauliProfileOddCommutatorSum a ω z r = pauliOddCommutatorSum r ω a z :=
  pauliProfileOddCommutatorSum_eq_model a ω z r

-- Unequal frequencies/dissipation and non-unit z detect an accidental argument swap.
example : pauliEvenCommutatorSum 2 3 2 5 = 52320 := by
  norm_num [pauliEvenCommutatorSum, pauliProfileB]
example : pauliProfileEvenCommutatorSum 2 3 5 2 = 52320 := by
  rw [pauliProfileEvenCommutatorSum_eq_model]
  norm_num [pauliEvenCommutatorSum, pauliProfileB]
example : pauliOddCommutatorSum 0 3 2 5 = 3120 := by
  norm_num [pauliOddCommutatorSum, pauliProfileB]
example : pauliProfileOddCommutatorSum 2 3 5 0 = 3120 := by
  rw [pauliProfileOddCommutatorSum_eq_model]
  norm_num [pauliOddCommutatorSum, pauliProfileB]

-- The matrix combination restricts to the independently stated scalar model.
example (x y : ℝ) :
    rawFourthOrderMPFMatrix (fun _ _ : Fin 1 => (x : ℂ))
      (fun _ _ : Fin 1 => (y : ℂ)) 0 0 = (rawFourthOrderMPF x y : ℂ) := by
  simp only [rawFourthOrderMPFMatrix, rawFourthOrderMPF, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring
