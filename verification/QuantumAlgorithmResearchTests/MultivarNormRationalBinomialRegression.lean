import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFilter
import QuantumAlgorithmResearch.MultivarNorm.QuadraticNormAttainer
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

/-! Executable rational certificates, exact target coefficients and physical branches. -/
namespace Tests.MultivarNormRationalBinomial
open Matrix QuantumAlgorithmResearch.MultivarNorm

example : ∀ (d z τ : ℚ), 0 < τ → 0 < rationalBinomialNorm d z →
    rationalBinomialCheck d z τ = true ∧ 1 ≤ rationalBinomialGrid τ ∧
    (rationalBinomialGrid τ : ℚ) < 4*(1+τ)/τ + 2 := rational_binomial_certificate

example : ∀ (d z τ : ℚ), 0 < τ → 0 < rationalBinomialNorm d z →
  (rationalBinomialScale d z τ : ℝ) =
    (1 + (τ : ℝ)) * quadraticBinomialScale (d : ℂ) (z : ℂ) ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := rationalBinomialWord (S := S) d z τ D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (rationalBinomialScale d z τ : ℂ)⁻¹ • reenteredQuadraticTarget (d : ℂ) (z : ℂ) A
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
      postselectionOutput (evaluate V cs) E E ψ = none) := rational_binomial_filter

#print axioms QuantumAlgorithmResearch.MultivarNorm.rational_binomial_certificate
#print axioms QuantumAlgorithmResearch.MultivarNorm.rational_binomial_filter
#eval (rationalBinomialGrid (1/10), rationalBinomialAmplitude 1 2 (1/10),
  rationalBinomialInternal 1 2 (1/10), rationalBinomialCheck 1 2 (1/10))
#eval rationalBinomialCheck 1 (-2) (1/1024)
#eval rationalBinomialCheck (1/1000000) (2/1000000) (1/10)
#eval rationalBinomialCheck 0 0 (1/10)

example : rationalBinomialGrid (1/10) = 45 := by norm_num [rationalBinomialGrid]
private theorem example_amplitude : rationalBinomialAmplitude 1 2 (1/10) = 11/15 := by
  have hf : ⌊(12150/11 : ℚ)⌋₊ = 1104 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  norm_num [rationalBinomialAmplitude, rationalBinomialSqrtDown, rationalBinomialScale,
    rationalBinomialNorm, rationalBinomialGrid]
  rw [hf]
  norm_num
example : rationalBinomialInternal 1 2 (1/10) = 1125/1331 := by
  norm_num [rationalBinomialInternal, example_amplitude,
    rationalBinomialScale, rationalBinomialNorm]
example : rationalBinomialCheck 1 (-2) (1/1024) = true :=
  (rational_binomial_certificate 1 (-2) (1/1024) (by norm_num)
    (by norm_num [rationalBinomialNorm])).1
example : rationalBinomialCheck (1/1000000) (2/1000000) (1/10) = true :=
  (rational_binomial_certificate _ _ _ (by norm_num) (by norm_num [rationalBinomialNorm])).1
example : rationalBinomialCheck 0 0 (1/10) = false := by
  simp [rationalBinomialCheck, rationalBinomialScale, rationalBinomialNorm]

-- The rounded rational certificate is run on an actual sharp original oracle.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := rationalBinomialWord (S := Fin 2) 1 2 (1/10) D P
    let E := quadraticExternal (S := Fin 2)
    adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 100/121 := by
  obtain ⟨_,D,P,h⟩ := rational_binomial_filter 1 2 (1/10) (by norm_num)
    (by norm_num [rationalBinomialNorm])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,hq,hg,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  have hβ : rationalBinomialScale 1 2 (1/10) = 11/5 := by
    norm_num [rationalBinomialScale, rationalBinomialNorm]
  have hv : (((11/5 : ℚ) : ℂ)⁻¹ • reenteredQuadraticTarget 1 2 quadraticSharpTuple) *ᵥ
      Pi.single 0 1 = (10/11 : ℂ) • Pi.single 0 1 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  refine ⟨D,P,U,hU,hq,hg,?_⟩
  rw [(hb (Pi.single 0 1)).2.1, hβ]
  simp only [Rat.cast_one, Rat.cast_ofNat]
  rw [hv]
  norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ, Pi.single_apply]

-- Exact coefficient correction preserves cancellation and the zero-output branch.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
    let cs := rationalBinomialWord (S := Fin 2) 1 (-2) (1/10) D P
    let E := quadraticExternal (S := Fin 2)
    postselectionProbability (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = 0 ∧
    postselectionOutput (evaluate (quadraticRaw U) cs) E E (Pi.single 0 1) = none := by
  obtain ⟨_,D,P,h⟩ := rational_binomial_filter 1 (-2) (1/10) (by norm_num)
    (by norm_num [rationalBinomialNorm])
  obtain ⟨U,hU,hs⟩ := quadratic_raw_of_contraction quadraticSharpTuple quadratic_sharp_block_contraction
  obtain ⟨_,_,_,_,_,hb⟩ := h (Fin 2) quadraticSharpTuple U hU hs
  refine ⟨D,P,U,hU,?_⟩
  apply (hb (Pi.single 0 1)).2.2.2.2
  rw [Matrix.smul_mulVec]
  have hv : reenteredQuadraticTarget (1 : ℂ) (-2) quadraticSharpTuple *ᵥ Pi.single 0 1 = 0 := by
    ext i
    fin_cases i <;> norm_num [reenteredQuadraticTarget, quadraticSharpTuple,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_succ, Pi.single_apply]
  norm_num only [Rat.cast_one, Rat.cast_neg, Rat.cast_ofNat]
  rw [hv, smul_zero]

-- Empty signals do not erase the declared syntactic query costs.
example : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
    adjointQueryCount (rationalBinomialWord (S := Fin 0) 1 2 (1/10) D P) = 5 ∧
    adjointGateCount (rationalBinomialWord (S := Fin 0) 1 2 (1/10) D P) = 16 := by
  obtain ⟨_,D,P,h⟩ := rational_binomial_filter 1 2 (1/10) (by norm_num)
    (by norm_num [rationalBinomialNorm])
  have hs : (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ))ᴴ *
      (1 : Matrix (QuadraticAux × Fin 0) (QuadraticAux × Fin 0) ℂ) *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ) =
      packingJointBlock quadraticF (fun _ : Bool => (0 : Matrix (Fin 0) (Fin 0) ℂ)) := by
    ext ⟨p,s⟩ j
    exact Fin.elim0 s
  obtain ⟨_,_,hq,hg,_,_⟩ := h (Fin 0) (fun _ => 0) 1 (by simp) hs
  exact ⟨D,P,hq,hg⟩

end Tests.MultivarNormRationalBinomial
