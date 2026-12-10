import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialConstructedFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexCertificate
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

/-! # Complete constructed-gate contracts and actual boundary executions -/
namespace Tests.MultivarNormDilation
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ (t : ℝ) (d : ℂ), 0 ≤ t → t^2+‖d‖ ≤ 1 →
    binomialPairDilation t d ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    (binomialPairDilation t d).submatrix (Fin.castAdd 2) (Fin.castAdd 2) =
      !![0,(t : ℂ); (t : ℂ),d] := binomial_pair_dilation

example : ∀ (t : ℝ) (d u : ℂ), 0 ≤ t → ‖u‖ ≤ 1 → t^2+‖d‖ ≤ 1 →
    let K := packingTransfer (reenteredQuadraticA u) (reenteredQuadraticH t u [])
      (reenteredQuadraticC t) d
    let D := binomialNumericalGate t d u
    D ∈ Matrix.unitaryGroup QuadraticWorkspace ℂ ∧
    (oneQueryClean binomialWorkFrame)ᴴ * D *
      oneQueryClean (1 : Matrix (PackingMemoryAux QuadraticAux (Fin 3))
        (PackingMemoryAux QuadraticAux (Fin 3)) ℂ) = K * binomialWorkFrameᴴ ∧
    D * oneQueryClean binomialSavedFrame = oneQueryClean binomialSavedFrame := binomial_numerical_gate

#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_pair_dilation
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_numerical_gate
#print axioms QuantumAlgorithmResearch.MultivarNorm.binomial_constructed_filter

-- G73 preserves all original-completion, same-word and Born quantifiers.
example : ∀ (t : ℝ) (d u : ℂ), 0 ≤ t → ‖u‖ ≤ 1 → t^2+‖d‖ ≤ 1 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := reenteredQuadraticWord (S := S) t u (binomialNumericalGate t d u) 1
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖^2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈ Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := binomial_constructed_filter

-- The singular boundary is defined, unitary and has the exact swap corner.
example : binomialCoupling 1 0 = 0 := by simp [binomialCoupling]
example : binomialPairDilation 1 0 ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  (binomial_pair_dilation 1 0 (by norm_num) (by norm_num)).1

-- No existential D/P remain: run the actual computed gate on a compatible raw U.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := reenteredQuadraticWord (S := Fin 2) 1 1 (binomialNumericalGate 1 0 1) 1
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
  refine ⟨U,hU,hq,hg,?_,(hb (Pi.single 1 1)).2.2.2.2 hz⟩
  rw [(hb (Pi.single 0 1)).2.1,hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

-- Complex coefficients pass through the explicit row with the original conjugations.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := reenteredQuadraticWord (S := Fin 2) (1/2) (Complex.I/2)
      (binomialNumericalGate (1/2) (Complex.I/2) (Complex.I/2)) 1
    let E := quadraticExternal (S := Fin 2)
    postselectionVector (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) =
      (5*Complex.I/8) • Pi.single 0 1 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 25/64 := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,_,_,_,hb⟩ := binomial_constructed_filter (1/2) (Complex.I/2) (Complex.I/2)
    (by norm_num) (by norm_num) (by norm_num) (Fin 2) quadraticSharpTuple U hU hs
  have hv : reenteredQuadraticTarget (Complex.I/2) (2*((1/2 : ℝ) : ℂ)^2*(Complex.I/2))
      quadraticSharpTuple *ᵥ Pi.single 0 1 = (5*Complex.I/8) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring
  refine ⟨U,hU,(hb (Pi.single 0 1)).1.trans hv,?_⟩
  rw [(hb (Pi.single 0 1)).2.1,hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply, norm_div, norm_mul]

-- The Gaussian-rational input generator feeds this explicit gate formula.
example : ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let d : ℚ × ℚ := (1,1)
    let z : ℚ × ℚ := (1,-1)
    let β := rationalBinomialComplexScale d z (1/10)
    let t := (rationalBinomialComplexAmplitude d z (1/10) : ℝ)
    let u := rationalBinomialComplex (rationalBinomialComplexInternal d z (1/10))
    let D := binomialNumericalGate t (rationalBinomialComplex d / (β : ℂ)) u
    let cs := rationalBinomialComplexWord (S := Fin 2) d z (1/10) D 1
    ProjectedUnitaryEncoding
      ((β : ℂ)⁻¹ • reenteredQuadraticTarget (1+Complex.I) (1-Complex.I) quadraticSharpTuple)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  refine ⟨U,hU,?_⟩
  simpa only [rationalBinomialComplex, Rat.cast_one, Rat.cast_neg, one_mul, neg_mul,
    sub_eq_add_neg] using rational_binomial_computed_circuit (1,1) (1,-1) (1/10)
      (by norm_num) (by norm_num [rationalBinomialComplexSize]) (Fin 2) quadraticSharpTuple U hU hs

-- Empty signal dimensions do not erase the actual instruction costs.
example : adjointQueryCount (reenteredQuadraticWord (S := Fin 0) 1 1 (binomialNumericalGate 1 0 1) 1) = 5 ∧
    adjointGateCount (reenteredQuadraticWord (S := Fin 0) 1 1 (binomialNumericalGate 1 0 1) 1) = 16 := by
  have hs : (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ))ᴴ *
      (1 : Matrix (QuadraticAux × Fin 0) (QuadraticAux × Fin 0) ℂ) *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ) =
      packingJointBlock quadraticF (fun _ : Bool => (0 : Matrix (Fin 0) (Fin 0) ℂ)) := by
    ext ⟨_,s⟩ _
    exact Fin.elim0 s
  obtain ⟨_,_,hq,hg⟩ := binomial_constructed_circuit 1 0 1 (by norm_num) (by norm_num)
    (by norm_num) (Fin 0) (fun _ => 0) 1 (by simp) hs
  exact ⟨hq,hg⟩

end Tests.MultivarNormDilation
