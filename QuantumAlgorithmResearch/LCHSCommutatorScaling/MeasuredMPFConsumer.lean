import Qatlib.Papers.CommutLCHS26.MainResults.MPFMeasured

/-!
# Measured MPF consumer for the Hermitian LCHS frequency family

For each fixed real frequency, consume the actual canonical integer nodes,
signed LCU, original ceil segmentation and measured protocol. No local-error,
amplification-error or joint-success certificate is an input. This unitary
frequency simulation alone does not prove the outer dissipative integral,
frequency-uniform quadrature bounds or elementary-gate implementation costs.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFConsumer

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.CommutLCHS26.MainResults

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The actual two-term Hermitian input at the same real frequency. -/
def frequencyTerms (H L : Matrix I I ℂ) (ω : ℝ) : List (Matrix I I ℂ) :=
  [H, ω • L]

/-- Joint Born success and the decoded output of the same measured frequency
simulation, with the physical target `exp(-i T (H + ω L))`. -/
theorem measured_frequency_simulation (H L : Matrix I I ℂ)
    (hH : H.IsHermitian) (hL : L.IsHermitian) (ω : ℝ)
    (m : ℕ) (hm : 0 < m) (T ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ψ : QState I) (hψ : Normalized ψ) :
    let xs := frequencyTerms H L ω
    let q := ChebyshevNodes.node m
    let a := ChebyshevNodes.weight m
    (1 - ε / 12) ^ 2 ≤ MPFMeasured.successProbability xs q a m T ε ψ ∧
      MPFMeasured.failureProbability xs q a m T ε ψ ≤ ε / 6 ∧
      MPFMeasured.successProbability xs q a m T ε ψ +
        MPFMeasured.failureProbability xs q a m T ε ψ = 1 ∧
      0 < MPFMeasured.successProbability xs q a m T ε ψ ∧
      ∃ φ : QState I, MPFMeasured.conditionalOutput xs q a m T ε ψ = some φ ∧
        IsNormalizedApplication
          (NormedSpace.exp (T • ((-Complex.I) • (H + ω • L)))) ψ φ (ε / 6) := by
  have hxs : ∀ A ∈ frequencyTerms H L ω, Aᴴ = A := by
    intro A hA
    simp only [frequencyTerms, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact hH.eq
    · simp only [Matrix.conjTranspose_smul, hL.eq, star_trivial]
  simpa only [frequencyTerms, List.sum_cons, List.sum_nil, add_zero] using
    MPFMeasured.chebyshev_guarantees (frequencyTerms H L ω) hxs m hm T ε hε hε1 ψ hψ

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFConsumer
