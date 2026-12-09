import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PinchingExponentialError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QsvtCore.QueryLowerBound

set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Matrix.Norms.L2Operator

-- Fin 2 is the two-state Bool register; both projectors have genuine rank one.
private def rankOneP : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, 0]]
private def rankOneQ : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 0], ![0, 1]]
private def offDiagonalH : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![1, -1]]

private theorem rankOneData :
    rankOneP * rankOneP = rankOneP ∧ rankOneQ * rankOneQ = rankOneQ ∧
    rankOneP.conjTranspose = rankOneP ∧ rankOneQ.conjTranspose = rankOneQ ∧
    rankOneP * rankOneQ = 0 ∧ rankOneQ * rankOneP = 0 ∧ offDiagonalH.IsHermitian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rankOneP, rankOneQ, offDiagonalH, Matrix.mul_apply, Fin.sum_univ_two]

example : rankOneP = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) ∧
    rankOneQ = outerProduct (Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2)) ∧ offDiagonalH 0 1 = 1 := by
  refine ⟨?_, ?_, rfl⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rankOneP, rankOneQ, outerProduct, Qatlib.Foundations.PureStateMath.Ket]

-- The non-diagonal Hamiltonian is consumed by both complete G15 estimates.
example (q : ℕ) :
    let GP := (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • rankOneP
    let GQ := (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • rankOneQ
    let K := rankOneP * offDiagonalH * rankOneP + rankOneQ * offDiagonalH * rankOneQ +
      (1 - rankOneP - rankOneQ) * offDiagonalH * (1 - rankOneP - rankOneQ)
    let U := NormedSpace.exp (Complex.I • offDiagonalH)
    ‖localPinchingBlock U 1 GP GQ (GP * GQ) -
        NormedSpace.exp (Complex.I • ((4 : ℂ) • K))‖ ≤ 12 * ‖offDiagonalH‖ ^ 2 ∧
    ‖(localPinchingBlock U 1 GP GQ (GP * GQ)) ^ q -
        NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))‖ ≤
      12 * (q : ℝ) * ‖offDiagonalH‖ ^ 2 := by
  obtain ⟨hP, hQ, hPh, hQh, hPQ, hQP, hH⟩ := rankOneData
  exact ⟨local_pinching_exponential_error 2 rankOneP rankOneQ offDiagonalH
      hP hQ hPh hQh hPQ hQP hH,
    local_pinching_exponential_power_error 2 rankOneP rankOneQ offDiagonalH
      hP hQ hPh hQh hPQ hQP hH q⟩



-- The same projectors and oracle feed the actual repeated forward-only word.
example (q : ℕ) :
    let GP := (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • rankOneP
    let GQ := (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • rankOneQ
    let U := NormedSpace.exp (Complex.I • offDiagonalH)
    let word := repeatAdjointWord (localPinchingWord 1 GP GQ (GP * GQ)) q
    evaluate U word = (localPinchingBlock U 1 GP GQ (GP * GQ)) ^ q ∧
      adjointQueryCount word = 4 * q ∧ adjointGateCount word = 10 * q ∧
      (∀ step ∈ word, step ≠ Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.backward) :=
  localPinchingWord_repeat_semantics_cost _ _ _ _ _ q

#print axioms local_pinching_exponential_error
#print axioms local_pinching_exponential_power_error
#print axioms localPinchingWord_repeat_semantics_cost
