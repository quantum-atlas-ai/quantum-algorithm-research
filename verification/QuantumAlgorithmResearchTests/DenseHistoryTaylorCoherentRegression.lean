import QuantumAlgorithmResearch.DenseHistory.TaylorCoherentOAA
import QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeData
import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteMagnitudeEncoding
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Literal finite-data and complete-workspace consumers. No exact real
magnitude equality or supplied reflection/LCU output law is assumed. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorCoherentRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical Matrix.Norms.L2Operator

open TaylorPrefixMasses TaylorStageAction TaylorRoutedStage TaylorReferenceLCU

-- A negative-time packet is computed by natural division from finite data.
example : TaylorMagnitudeData.produce (7/5) (3/2) (-1/8) 5 = ⟨5,32⟩ := by
  norm_num [TaylorMagnitudeData.produce, TaylorMagnitudeData.sample,
    TaylorMagnitudeData.quotientNumerator, TaylorMagnitudeData.denominator]

example : TaylorMagnitudeData.inputOK (7/5) (3/2) (-1/8) = true := by
  rw [TaylorMagnitudeData.inputOK_iff]
  norm_num

-- Neither zero time nor zero bit precision creates an illicit positive numerator.
example (L U : ℚ) (b : ℕ) : (TaylorMagnitudeData.produce L U 0 b).p = 0 :=
  (TaylorMagnitudeData.zero_time L U b).1

example (L U τ : ℚ) (hcheck : TaylorMagnitudeData.inputOK L U τ = true) :
    (TaylorMagnitudeData.produce L U τ 0).p = 0 :=
  TaylorMagnitudeData.precision_zero_numerator L U τ hcheck

-- The actual OAA syntax charges both directions, including its literal inverse body.
example (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a) :
    TaylorQueryInstructions.forwardCount
        (TaylorCoherentOAA.instructions weights k K a n τ seed) = 2*K ∧
      TaylorQueryInstructions.backwardCount
        (TaylorCoherentOAA.instructions weights k K a n τ seed) = K :=
  TaylorCoherentOAA.direction_counts weights k K a n τ seed

-- Intertwining covers every old-workspace vector, not just the success corner.
example (weights : List ℕ) (k K a n : ℕ) (τ : ℚ) (seed : Reg a)
    (Q : Matrix
      (TaylorCoherentOAA.Old (TaylorPrefixMasses.width weights) K a n)
      (TaylorCoherentOAA.Old (TaylorPrefixMasses.width weights) K a n) ℂ) :
    evaluate (TaylorCoherentOAA.source (TaylorPrefixMasses.width weights) K a n Q)
        (TaylorQueryInstructions.compile
          (TaylorCoherentOAA.instructions weights k K a n τ seed)) *
        TaylorCoherentOAA.scratchFrame (TaylorPrefixMasses.width weights) K a n =
      TaylorCoherentOAA.scratchFrame (TaylorPrefixMasses.width weights) K a n *
        coherentOAAOperator
          (evaluate Q (TaylorQueryInstructions.compile
            (TaylorActualLCU.instructions weights k K a n τ)))
          (TaylorReferenceLCU.initialFrame weights K a n seed) :=
  TaylorCoherentOAA.instructions_intertwining weights k K a n τ seed Q

-- K=0 performs no source query even after amplification and added reflections.
example (weights : List ℕ) (k a n : ℕ) (τ : ℚ) (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile
      (TaylorCoherentOAA.instructions weights k 0 a n τ seed)) = 0 := by
  have h := (TaylorCoherentOAA.compiled_resources weights k 0 a n τ seed).1
  simpa only [Nat.mul_zero] using h

-- A real normalization, possibly irrational, is connected by enclosure evidence;
-- the actual finite producer and circuit do not read that real normalization.
set_option maxHeartbeats 800000 in
example (L U τ : ℚ) (b K k a n : ℕ)
    (hcheck : TaylorMagnitudeData.inputOK L U τ = true)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (hlo : (L:ℝ) ≤ α) (hhi : α ≤ (U:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorFiniteMagnitudeEncoding.table L U τ b K)) K a n)
      (Physical (width (TaylorFiniteMagnitudeEncoding.table L U τ b K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorFiniteMagnitudeEncoding.table L U τ b K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H) :
    BlockEncoding (hamiltonianEvolution H (τ:ℝ))
      (evaluate Qsrc (TaylorQueryInstructions.compile
        (TaylorFiniteMagnitudeEncoding.instructions L U τ b K k a n)))
      (initialFrame (TaylorFiniteMagnitudeEncoding.table L U τ b K) K a n seed)
      (initialFrame (TaylorFiniteMagnitudeEncoding.table L U τ b K) K a n seed)
      2 (TaylorFiniteMagnitudeEncoding.finiteError L U τ b K k:ℝ) :=
  TaylorFiniteMagnitudeEncoding.actual_finite_error_encoding L U τ b K k a n hcheck H hH α hα
    hHnorm hlo hhi V hV Qsrc hsrc seed hcorner

-- Full actual amplified output against the independently specified original H.
-- There is no p/Q=alpha*abs(tau), reflection law, or LCU success premise.
set_option maxHeartbeats 800000 in
example (p Q K k a n : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (TaylorCoherentOAA.source (width (TaylorWeightedPolynomial.lengthTable p Q K))
          K a n Qsrc)
          (TaylorQueryInstructions.compile (TaylorCoherentOAA.instructions
            (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ seed)) *ᵥ
          (TaylorCoherentOAA.scratchFrame (width (TaylorWeightedPolynomial.lengthTable p Q K))
            K a n *ᵥ (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed *ᵥ ψ)) -
        TaylorCoherentOAA.scratchFrame (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n *ᵥ
          (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed *ᵥ
            (hamiltonianEvolution H (τ:ℝ) *ᵥ ψ)))‖ ≤
      Real.sqrt (2*coherentOAAError (TaylorMagnitudeApproximation.totalError p Q K k α τ))*
        ‖toEuclidean_fromVec ψ‖ :=
  TaylorCoherentOAA.actual_hamiltonian_consumer p Q K k a n hQ hp τ H hH α hα hHnorm
    V hV Qsrc hsrc seed hcorner ψ

end QuantumAlgorithmResearchTests.DenseHistoryTaylorCoherentRegression
