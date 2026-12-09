import QuantumAlgorithmResearch.DenseHistory.TaylorHamiltonianPolynomial
import QuantumAlgorithmResearch.DenseHistory.TaylorZeroReflection
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-! Independent target exponential and exact finite reflection consumers.
The source contract, exact parameter relation and clean ladder are explicit. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorEvolutionReflectionRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- The matrix series tail also accepts the empty index type, without NormOneClass.
example (K : ℕ) :
    ‖TaylorHamiltonianPolynomial.matrixPolynomial (0 : Matrix (Fin 0) (Fin 0) ℂ) K -
      NormedSpace.exp (0 : Matrix (Fin 0) (Fin 0) ℂ)‖ ≤
      2*(0:ℝ)^(K+1)/((K+1).factorial:ℝ) :=
  TaylorHamiltonianPolynomial.matrix_exp_remainder 0 0 K (by norm_num) (by norm_num) (by simp)

-- The independent original-H exponential, not a presumed unitary Taylor polynomial.
set_option maxHeartbeats 800000 in
example (p Q K k a n : ℕ) (hQpos : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = TaylorRoutedStage.portOracle
      (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (hparam : (p:ℝ)/Q = α*|(τ:ℝ)|) :
    hamiltonianEvolution H (τ:ℝ) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      Qatlib.Concepts.BlockEncoding.BlockEncoding (hamiltonianEvolution H (τ:ℝ))
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        2 (4*(1/(2:ℝ)^k) + 2*(α*|(τ:ℝ)|)^(K+1)/((K+1).factorial:ℝ)) :=
  ⟨TaylorHamiltonianPolynomial.target_unitary H hH τ,
    TaylorHamiltonianPolynomial.actual_scale_two_encoding p Q K k a n hQpos hp τ H α hα hHnorm
      V hV Qsrc hsrc seed hcorner hparam⟩

-- Exact coherent action and the cost of the same finite tag word. Only ladder work is clean.
example (m : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg m)) :
    Run 1 (reflectionCompile ((TaylorZeroReflection.instructions m).map TaylorFiniteInstructions.interpret))
        (reflectionEmbed m ψ) =
      reflectionEmbed m (ApplyGate
        (ReflectionAbout (outerProduct (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin m => false)))) ψ) ∧
      QueryCount (reflectionCompile
        ((TaylorZeroReflection.instructions m).map TaylorFiniteInstructions.interpret)) = 0 ∧
      GateCount (reflectionCompile
        ((TaylorZeroReflection.instructions m).map TaylorFiniteInstructions.interpret)) =
        (if m=0 then 0 else if m=1 then 4 else 2*m+30*(m-1)+10) :=
  ⟨TaylorZeroReflection.clean_action m ψ, (TaylorZeroReflection.resources m).2⟩

example : TaylorZeroReflection.instructions 0 = [] := TaylorZeroReflection.zero_word

example : (TaylorZeroReflection.instructions 1).length = 4 := TaylorZeroReflection.one_length

end QuantumAlgorithmResearchTests.DenseHistoryTaylorEvolutionReflectionRegression
