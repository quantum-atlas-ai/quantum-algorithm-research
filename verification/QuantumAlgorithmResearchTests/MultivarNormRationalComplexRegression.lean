import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
import Mathlib.Tactic.NormNum.NatSqrt
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Full G49 type, executable Gaussian-rational data, and same-oracle physical tests. -/
namespace Tests.MultivarNormRationalComplex
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (d z : ℚ × ℚ) (τ : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z →
  let β := rationalBinomialComplexScale d z τ
  let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
  0 < β ∧ B ≤ (β : ℝ) ∧ (β : ℝ) ≤ (1+(τ : ℝ))*B ∧
  rationalBinomialComplexCheck d z τ = true ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := rationalBinomialComplexWord (S := S) d z τ D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (β : ℂ)⁻¹ • reenteredQuadraticTarget
    (rationalBinomialComplex d) (rationalBinomialComplex z) A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := rational_binomial_complex_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.rational_binomial_complex_filter
#print axioms QuantumAlgorithmResearch.MultivarNorm.rational_binomial_complex_upper
#eval (rationalBinomialComplexScale (1,1) (2,2) (1/10),
  rationalBinomialComplexAmplitude (1,1) (2,2) (1/10),
  rationalBinomialComplexInternal (1,1) (2,2) (1/10),
  rationalBinomialComplexCheck (1,1) (2,2) (1/10))
#eval rationalBinomialComplexCheck (0,1) (2,0) (1/1024)
#eval rationalBinomialComplexCheck (1/1000000,1/1000000) (0,2/1000000) (1/10)
#eval rationalBinomialComplexCheck (0,1) (0,0) (1/10)
#eval rationalBinomialComplexCheck (0,0) (0,0) (1/10)

example : rationalBinomialComplexCheck (0,1) (2,0) (1/1024) = true :=
  rational_binomial_complex_check _ _ _ (by norm_num)
    (by norm_num [rationalBinomialComplexSize])
example : rationalBinomialComplexCheck (0,1) (0,0) (1/10) = true :=
  rational_binomial_complex_check _ _ _ (by norm_num)
    (by norm_num [rationalBinomialComplexSize])
example : rationalBinomialComplexCheck (0,0) (0,0) (1/10) = false := by
  simp [rationalBinomialComplexCheck, rationalBinomialComplexScale,
    rationalBinomialScale, rationalBinomialNorm, rationalBinomialComplexUpper,
    rationalBinomialComplexSize]

private theorem example_scale : rationalBinomialComplexScale (1,1) (2,2) (1/10) = 5760/1991 := by
  have hf : ⌊(32761/2 : ℚ)⌋₊ = 16380 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  norm_num [rationalBinomialComplexScale, rationalBinomialScale, rationalBinomialNorm,
    rationalBinomialComplexUpper, rationalBinomialComplexSlack, rationalBinomialComplexSize,
    rationalBinomialComplexSquare, rationalBinomialSqrtDown, rationalBinomialGrid]
  rw [hf]
  norm_num

-- Both coordinates are nonzero and their true norms are irrational; the scale stays rational.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := rationalBinomialComplexWord (S := Fin 2) (1,1) (2,2) (1/10) D P
    let E := quadraticExternal (S := Fin 2)
    adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionVector (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      ((1991/2880 : ℂ)*(1+Complex.I)) • Pi.single 0 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      3964081/4147200 := by
  obtain ⟨_,_,_,_,D,P,h⟩ := rational_binomial_complex_filter (1,1) (2,2) (1/10)
    (by norm_num) (by norm_num [rationalBinomialComplexSize])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,hq,hg,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  have hv : (((5760/1991 : ℚ) : ℂ)⁻¹ • reenteredQuadraticTarget
      (rationalBinomialComplex (1,1)) (rationalBinomialComplex (2,2)) quadraticSharpTuple) *ᵥ
      Pi.single 0 1 = ((1991/2880 : ℂ)*(1+Complex.I)) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [rationalBinomialComplex, reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
  refine ⟨D,P,U,hU,hq,hg,?_,?_⟩
  · rw [(hb (Pi.single 0 1)).1, example_scale]
    exact hv
  · rw [(hb (Pi.single 0 1)).2.1, example_scale, hv]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply, Complex.sq_norm, Complex.normSq_apply]

-- The complex cancellation is exact despite both norm and amplitude rounding.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := rationalBinomialComplexWord (S := Fin 2) (1,1) (-2,-2) (1/10) D P
    let E := quadraticExternal (S := Fin 2)
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 0 ∧
    postselectionOutput (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = none := by
  obtain ⟨_,_,_,_,D,P,h⟩ := rational_binomial_complex_filter (1,1) (-2,-2) (1/10)
    (by norm_num) (by norm_num [rationalBinomialComplexSize])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,_,_,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  refine ⟨D,P,U,hU,?_⟩
  apply (hb (Pi.single 0 1)).2.2.2.2
  rw [Matrix.smul_mulVec]
  have hv : reenteredQuadraticTarget (rationalBinomialComplex (1,1))
      (rationalBinomialComplex (-2,-2)) quadraticSharpTuple *ᵥ Pi.single 0 1 = 0 := by
    ext i
    fin_cases i <;> norm_num [rationalBinomialComplex, reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
  rw [hv, smul_zero]

-- Empty signal does not erase syntactically executed original queries.
example : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
    adjointQueryCount (rationalBinomialComplexWord (S := Fin 0) (0,1) (0,0) (1/10) D P) = 5 ∧
    adjointGateCount (rationalBinomialComplexWord (S := Fin 0) (0,1) (0,0) (1/10) D P) = 16 := by
  obtain ⟨_,_,_,_,D,P,h⟩ := rational_binomial_complex_filter (0,1) (0,0) (1/10)
    (by norm_num) (by norm_num [rationalBinomialComplexSize])
  have hs : (quadraticFrame.kronecker (1 : Matrix (Fin 0) (Fin 0) ℂ))ᴴ *
      (1 : Matrix (QuadraticAux × Fin 0) (QuadraticAux × Fin 0) ℂ) *
      quadraticFrame.kronecker (1 : Matrix (Fin 0) (Fin 0) ℂ) =
      packingJointBlock quadraticF (fun _ => 0) := by ext ⟨_,i⟩ _; exact Fin.elim0 i
  obtain ⟨_,_,hq,hg,_,_⟩ := h (Fin 0) (fun _ => 0) 1 (by simp) hs
  exact ⟨D,P,hq,hg⟩

end Tests.MultivarNormRationalComplex
