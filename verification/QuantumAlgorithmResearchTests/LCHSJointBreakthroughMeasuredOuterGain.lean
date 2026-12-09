module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFOuterGain
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

public section

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFOuterGain

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The exact-node aggregate of the unitary frequency rows has an
exponentially amplified relative error when a lowering endpoint flip
retains a first-field alias. The supplied Taylor bound concerns the
actual exact-node unitaries, including their sinc derivative. -/
theorem actual_exact_node_endpoint_gain {I : Type} {J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (loss : I → ℝ) (V : Matrix I I ℂ) (k : J → ℝ) (w : J → ℂ)
    (T ω d mass err growth : ℝ) (y z : I) (hz : loss z = 2 * d) :
    let L := Matrix.diagonal (fun i => (loss i : ℂ))
    let H := ω • V
    let X := T • ((-Complex.I) • H - L)
    let K := NormedSpace.exp X
    let Q := ∑ j, w j • NormedSpace.exp (T • ((-Complex.I) • (H + k j • L)))
    let D := (-Complex.I) *
      ((T : ℂ) * (∑ j, w j *
        Complex.exp ((-Complex.I) * ((k j * T * (2 * d - 1) : ℝ) : ℂ)) *
        (Real.sinc (k j * T) : ℂ)) -
        ((Real.exp (-T * (2 * d - 1)) * Real.sinh T : ℝ) : ℂ))
    ‖K * Matrix.diagonal (fun i => (Real.exp (T * loss i) : ℂ))‖ ≤ Real.exp growth →
    mass ≤ ‖D‖ →
    ‖(Q - K) y z - ω • D‖ ≤ err →
    (|ω| * mass - err) * Real.exp (T * (2 * d)) / Real.exp growth ≤
      ‖(Q - K) * NormedSpace.exp (-X)‖ := by
  intro L H X K Q D hheat hmass hjet
  have hInv : NormedSpace.exp (-X) * K = 1 := by
    change NormedSpace.exp (-X) * NormedSpace.exp X = 1
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have h := right_relative_lower_of_heat_scaled_entry_jet Q K (NormedSpace.exp (-X))
    (fun i => T * loss i) y z D ω mass err (Real.exp growth) hInv
    (Real.exp_pos _) hheat hmass hjet
  simpa only [hz] using h

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
