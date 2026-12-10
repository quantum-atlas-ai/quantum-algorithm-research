import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeConsumer
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! Strict independent statements for the literal two-matrix family.
The tests fix original word, ideal coefficient, norm, visits and boundaries. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterNearOppositeTests
open Matrix Filter Topology
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,-Complex.I]
private def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0,Complex.I;Complex.I,0]
private def A (ε : ℝ) := (1/2 : ℝ) • (X+ε • Y)
private def B (ε : ℝ) := (1/2 : ℝ) • (-X+ε • Y)

theorem literal_defect_derivative (k : ℕ) :
    HasDerivAt (fun ε : ℝ =>
      suzukiSeries (recursiveSuzukiGenerators [A ε,B ε] k) (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • (ε • Y)^(2*k+3))
      ((-leadingConstant k) • Y) 0 := by
  have h := normalizedDefect_hasDerivAt k
  unfold normalizedDefect at h
  simp only [near_sum] at h
  simpa only [nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y] using! h

theorem literal_defect_zero (k : ℕ) :
    suzukiSeries (recursiveSuzukiGenerators [A 0,B 0] k) (2*k+3) -
      (((2*k+3).factorial : ℝ)⁻¹) • ((0 : ℝ) • Y)^(2*k+3) = 0 := by
  have h := normalizedDefect_zero k
  unfold normalizedDefect at h
  simp only [near_sum] at h
  simpa only [nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y] using! h

theorem literal_slope_norm (k : ℕ) :
    Tendsto (fun ε : ℝ => ‖ε⁻¹ •
      (suzukiSeries (recursiveSuzukiGenerators [A ε,B ε] k) (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • (ε • Y)^(2*k+3))‖)
      (𝓝[≠] 0) (𝓝 (leadingConstant k)) := by
  have h := normalizedDefect_slope_norm k
  unfold normalizedDefect at h
  simp only [near_sum] at h
  simpa only [nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y] using! h

theorem literal_derivative_nonzero (k : ℕ) :
    0 < ‖(-leadingConstant k) • Y‖ := by
  change 0 < ‖(-leadingConstant k) • axisY‖
  rw [leading_derivative_norm]
  exact leadingConstant_pos k

theorem literal_noncommuting (ε : ℝ) (hε : ε ≠ 0) : A ε*B ε ≠ B ε*A ε := by
  simpa only [nearA_eq,nearB_eq,axisX,axisY,TrotterPauliResearch.iX,TrotterPauliResearch.iZ,
    A,B,X,Y] using! near_noncommuting ε hε

theorem original_tensor_ordered_consumer (N k r : ℕ) (ε t : ℝ) (hr : 0 < r) :
    let hs := interleaved N (A ε) (B ε)
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length=r*(4*N*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤
        TrotterIntegralResearch.orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*(k+1)) *
          |t|^(2*k+3) / ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  simpa only [nearInput,nearBudget,nearA_eq,nearB_eq,axisX,axisY,
    TrotterPauliResearch.iX,TrotterPauliResearch.iZ,A,B,X,Y] using!
      near_actual_ordered_upper_cost N k r ε t hr

theorem zero_signal_still_charges_positions (N k r : ℕ) :
    (recursiveSuzukiWord (interleaved N (A 0) (B 0)) k 0 r).length = r*(4*N*5^k) :=
  interleaved_word_length N _ _ k 0 r

theorem zero_repetitions (N k : ℕ) (ε t : ℝ) :
    (recursiveSuzukiWord (interleaved N (A ε) (B ε)) k t 0).prod=1 := by
  simp [recursiveSuzukiWord]

theorem empty_register (k r : ℕ) (ε t : ℝ) :
    (recursiveSuzukiWord (interleaved 0 (A ε) (B ε)) k t r).length=0 := by
  rw [interleaved_word_length]
  simp

theorem square_zero_variation_model : (tangentPair (0 : Matrix (Fin 2) (Fin 2) ℂ) 1)^2=0 := by
  apply TrivSqZeroExt.ext <;> simp [pow_two]

theorem componentwise_product_is_different : ((0,1) : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)^2 ≠ 0 := by
  intro h
  have he := congrArg Prod.snd h
  norm_num at he

#print axioms literal_defect_derivative
#print axioms literal_defect_zero
#print axioms literal_slope_norm
#print axioms literal_derivative_nonzero
#print axioms literal_noncommuting
#print axioms original_tensor_ordered_consumer
#print axioms zero_signal_still_charges_positions
#print axioms zero_repetitions
#print axioms empty_register
#print axioms square_zero_variation_model
#print axioms componentwise_product_is_different
end TrotterNearOppositeTests
