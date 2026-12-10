import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarCircuit
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Mathlib.Tactic.NormNum.NatSqrt
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

set_option autoImplicit false
set_option warningAsError true

namespace Tests.MultivarNormScalar
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example (c : ℚ × ℚ) (N : ℕ) (hc : rationalBinomialComplexSquare c ≤ 1) (hN : 0 < N) :
    binomialScalarGate c N ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖^2 ≤
      4*(binomialScalarErrorSquare c N : ℝ) ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖^2 < 12/(N : ℝ) :=
  binomial_scalar_accuracy c N hc hN

example (c : ℚ × ℚ) (η : ℚ) (hc : rationalBinomialComplexSquare c ≤ 1) (hη : 0 < η) :
    let N := binomialScalarPrecisionGrid η
    binomialScalarGate c N ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialScalarGate c N-binomialScalarDilation (rationalBinomialComplex c)‖ < (η : ℝ) ∧
    1 ≤ N ∧ (N : ℚ) < 12/η^2+2 := binomial_scalar_precision c η hc hη

#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_scalar_accuracy
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_scalar_precision
#eval binomialScalarSphere (1/2,1/2) 16
#eval binomialScalarPrecisionGrid (1/10)

example : binomialScalarSphere (1/2,1/2) 16 = (432/857,432/857,601/857) := by
  norm_num [binomialScalarSphere,binomialScalarDenom,binomialScalarLower,
    rationalBinomialSqrtDown,rationalBinomialComplexSquare]

example : binomialScalarSphere (0,0) 16 = (0,0,1) := by
  norm_num [binomialScalarSphere,binomialScalarDenom,binomialScalarLower,
    rationalBinomialSqrtDown,rationalBinomialComplexSquare]

example : binomialScalarSphere (3/5,4/5) 16 = (3/5,4/5,0) := by
  norm_num [binomialScalarSphere,binomialScalarDenom,binomialScalarLower,
    rationalBinomialSqrtDown,rationalBinomialComplexSquare]

example : binomialScalarPrecisionGrid (1/10) = 1201 := by
  norm_num [binomialScalarPrecisionGrid]

-- Every direction of the complex non-axis sample is certified, not only the clean corner.
example : binomialScalarGate (1/2,1/2) (binomialScalarPrecisionGrid (1/100)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ ∧
    ‖binomialScalarGate (1/2,1/2) (binomialScalarPrecisionGrid (1/100))-
      binomialScalarDilation (rationalBinomialComplex (1/2,1/2))‖ < 1/100 := by
  have h := binomial_scalar_precision (1/2,1/2) (1/100)
    (by norm_num [rationalBinomialComplexSquare]) (by norm_num)
  exact ⟨h.1,by simpa using h.2.1⟩



#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_approx_numerical_gate
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_approx_filter

-- A real compatible raw oracle is run with produced approximate D and exact grade gates.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := binomialCoordinateWord (S := Fin 2) ((1/2 : ℚ) : ℝ) (rationalBinomialComplex (0,1/2))
      (binomialApproxNumericalGate (1/2) (0,1/2) (0,1/2) (1/1000)) 1
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    |postselectionProbability (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal
      (Pi.single 0 1)-25/64| ≤ 127/5000 := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  have hc : rationalBinomialComplex (0,1/2) = Complex.I/2 := by
    norm_num [rationalBinomialComplex]; ring
  obtain ⟨hw,hq,hg,_,hp⟩ := binomial_approx_filter (1/2) (0,1/2) (0,1/2) (1/1000)
    (by norm_num) (by norm_num) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    (Fin 2) quadraticSharpTuple U hU hs
  have hψ : Qatlib.Foundations.PureStateMath.Normalized (Pi.single (0 : Fin 2) (1 : ℂ)) := by
    norm_num [Qatlib.Foundations.PureStateMath.Normalized,Fin.sum_univ_succ,Pi.single_apply]
  have herr := hp (Pi.single 0 1) hψ
  let Q := reenteredQuadraticTarget (rationalBinomialComplex (0,1/2))
    (2*((1/2 : ℚ) : ℂ)^2*rationalBinomialComplex (0,1/2)) quadraticSharpTuple
  have hv : Q *ᵥ Pi.single 0 1 = (5*Complex.I/8) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [Q,hc,reenteredQuadraticTarget,quadraticSharpTuple,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply]; ring
  have hn2 : ‖stateVector (Q *ᵥ Pi.single 0 1)‖^2 = 25/64 := by
    rw [hv]
    norm_num [stateVector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Pi.single_apply,norm_mul,norm_div]
  have hn : ‖stateVector (Q *ᵥ Pi.single 0 1)‖ = 5/8 := by
    nlinarith [norm_nonneg (stateVector (Q *ᵥ Pi.single 0 1))]
  refine ⟨U,hU,hw,hq,hg,?_⟩
  change |_-‖stateVector (Q *ᵥ Pi.single 0 1)‖^2| ≤ _ at herr
  rw [hn] at herr
  have hsq : (5/8 : ℝ)^2=25/64 := by norm_num
  have hbudget : (20*((1/1000 : ℚ) : ℝ))*(2*(5/8)+20*((1/1000 : ℚ) : ℝ))=127/5000 := by norm_num
  rw [hsq,hbudget] at herr
  exact herr

end Tests.MultivarNormScalar
