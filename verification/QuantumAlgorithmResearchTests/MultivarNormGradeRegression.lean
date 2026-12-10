import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeEmittedWord
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import Qatlib.Concepts.BlockEncoding.Postselection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

namespace Tests.MultivarNormGrades
open Matrix QuantumAlgorithmResearch.MultivarNorm

example (t : ℝ) (u : ℂ) (s : Fin 2) :
    responseGrade (reenteredQuadraticH t u) s = Submodule.span ℂ {binomialGradeVector t u s} :=
  binomial_grade_spaces t u s
example (t : ℝ) (u : ℂ) (s : Fin 2) :
    responseGradeFrame (reenteredQuadraticH t u) s *
      (responseGradeFrame (reenteredQuadraticH t u) s)ᴴ = binomialGradeProjector t u s :=
  binomial_grade_projectors t u s
example (t : ℝ) (u : ℂ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (S : Type) [Fintype S] [DecidableEq S] :
    reenteredQuadraticWord (S := S) t u D P = binomialCoordinateWord (S := S) t u D P :=
  binomial_coordinate_word t u D P S
example (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) =
      binomialGradeGate (t : ℝ) (rationalBinomialComplex u) s ∧
    Function.Involutive (binomialGradePermutation t u s) ∧
    ∀ r c, binomialGradeGateRat t u s r c = 0 ∨ binomialGradeGateRat t u s r c = 1 :=
  binomial_grade_emit t u s

#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_grade_spaces
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_grade_projectors
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_coordinate_word
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_grade_emit

#eval (binomialGradeEnabled 1 (0,0) 0, binomialGradeEnabled 1 (0,0) 1,
  binomialGradeEnabled (1/1000000) (0,1) 1, binomialGradeEnabled 0 (1,1) 0)
#eval (binomialGradeGateRat 1 (1,1) 0 (binomialActiveAddress 1) (binomialSavedAddress 1),
  binomialGradeGateRat 1 (1,1) 1 (binomialActiveAddress 0) (binomialSavedAddress 0))

example : binomialGradeGateRat 1 (1,1) 0 (binomialActiveAddress 1) (binomialSavedAddress 1) = 1 := by
  norm_num [binomialGradeGateRat, binomialGradePermutation, binomialGradeEnabled,
    binomialActiveAddress, binomialSavedAddress]
example : binomialGradeGateRat 1 (0,0) 1 = 1 := by
  ext r c
  simp [binomialGradeGateRat, binomialGradePermutation, binomialGradeEnabled, Matrix.one_apply]
example (u : ℂ) (s : Fin 2) :
    responseGradeFrame (reenteredQuadraticH 0 u) s *
      (responseGradeFrame (reenteredQuadraticH 0 u) s)ᴴ = 0 := by
  rw [binomial_grade_projectors]
  fin_cases s <;> simp [binomialGradeProjector]
example : binomialGradeProjector (-1) Complex.I 1 = binomialCoordinateProjector 0 := by
  norm_num [binomialGradeProjector]
example : binomialGradeEnabled (1/1000000) (0,1) 1 = true := by
  norm_num [binomialGradeEnabled]

-- The emitted grade matrices are used by a physical noncommuting original oracle.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := binomialEmittedWord (S := Fin 2) 1 (1,0) (binomialNumericalGate 1 0 1) 1
    let E := quadraticExternal (S := Fin 2)
    adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 1 1) = 0 ∧
    postselectionOutput (evaluate (quadraticRaw U) cs) E E (Pi.single 1 1) = none := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,hq,hg,_,hb⟩ := binomial_constructed_filter 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (Fin 2) quadraticSharpTuple U hU hs
  simp only [Complex.ofReal_one] at hb
  have hv : reenteredQuadraticTarget 0 (2*(1 : ℂ)^2*1) quadraticSharpTuple *ᵥ Pi.single 0 1 =
      Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  have hz : reenteredQuadraticTarget 0 (2*(1 : ℂ)^2*1) quadraticSharpTuple *ᵥ Pi.single 1 1 = 0 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  refine ⟨U,hU,?_⟩
  rw [binomial_emitted_word]
  norm_num only [rationalBinomialComplex, Rat.cast_one, Rat.cast_zero, zero_mul, add_zero]
  refine ⟨hq,hg,?_,(hb (Pi.single 1 1)).2.2.2.2 hz⟩
  rw [(hb (Pi.single 0 1)).2.1,hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

-- The finite Gaussian-rational input generator and emitted grade tables share the same real oracle.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let d : ℚ × ℚ := (1,1)
    let z : ℚ × ℚ := (1,-1)
    let β := rationalBinomialComplexScale d z (1/10)
    let t := rationalBinomialComplexAmplitude d z (1/10)
    let u := rationalBinomialComplexInternal d z (1/10)
    let D := binomialNumericalGate (t : ℝ) (rationalBinomialComplex d / (β : ℂ))
      (rationalBinomialComplex u)
    let cs := binomialEmittedWord (S := Fin 2) t u D 1
    ProjectedUnitaryEncoding
      ((β : ℂ)⁻¹ • reenteredQuadraticTarget (1+Complex.I) (1-Complex.I) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  refine ⟨U,hU,?_⟩
  simpa only [rationalBinomialComplex, Rat.cast_one, Rat.cast_neg, one_mul, neg_mul,
    sub_eq_add_neg] using rational_binomial_emitted_circuit (1,1) (1,-1) (1/10)
      (by norm_num) (by norm_num [rationalBinomialComplexSize]) (Fin 2) quadraticSharpTuple U hU hs

-- Zero grade and nonzero grade outputs are both exactly unitary tables.
example (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) ∈
      Matrix.unitaryGroup QuadraticWorkspace ℂ := binomial_grade_emitted_unitary t u s

-- Empty signal registers retain all paid instructions of the exact emitted word.
example : adjointQueryCount (binomialEmittedWord (S := Fin 0) 0 (0,0) 1 1) = 5 ∧
    adjointGateCount (binomialEmittedWord (S := Fin 0) 0 (0,0) 1 1) = 16 := by
  simp [binomialEmittedWord, binomialEmittedStep, feedbackExpandWord,
    oneQuerySignalWord, adjointCircuit, adjointInstruction, adjointQueryCount, adjointGateCount]

end Tests.MultivarNormGrades
