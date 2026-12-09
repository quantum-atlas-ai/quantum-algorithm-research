import QuantumAlgorithmResearch.DenseHistory.TaylorActualLCU
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess

/-! Consumers of one actual finite Taylor LCU program, with original table inputs,
source-access premises, complete PREPARE charges and normalization-two error. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorLCURegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- No supplied prepared state, table normalization or polynomial action law.
set_option maxHeartbeats 800000 in
example (p Q K k a n : ℕ) (hQpos : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = TaylorRoutedStage.portOracle
      (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile
      (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) ≤
        2*((32*TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)+4)*
          (TaylorPrefixMasses.produce (TaylorWeightedPolynomial.lengthTable p Q K)).length) +
          K*(1200*TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)+604+6*a)+
            1200*TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q K)+606 ∧
      ‖(2:ℂ) • Qatlib.Concepts.Execution.WorkspaceCP.compress
          (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
          (evaluate Qsrc (TaylorQueryInstructions.compile
            (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
          (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed) -
        ∑ l : Fin (K+1), (((p:ℂ)/Q)^l.val / (l.val.factorial:ℂ)) •
          (TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ)^l.val •
            (Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber seed) V (encodingFiber seed))^l.val)‖ ≤
        4*(1/(2:ℝ)^k) :=
  ⟨(TaylorActualLCU.compiled_resources (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ).1,
    TaylorActualLCU.compiled_gateCount_descriptor_bound
      (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ,
    TaylorActualLCU.actual_normalized_taylor_error p Q K k a n hQpos hp τ V hV Qsrc hsrc seed⟩

-- At degree zero the source matrix can be arbitrary: the program makes no query.
set_option maxHeartbeats 800000 in
example (p Q k a n : ℕ) (hQpos : 0 < Q) (hp : 2*p ≤ Q) (τ : ℚ)
    (Qsrc : Matrix
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q 0)) 0 a n)
      (TaylorStageAction.Physical (TaylorPrefixMasses.width (TaylorWeightedPolynomial.lengthTable p Q 0)) 0 a n) ℂ)
    (seed : Reg a) :
    ‖(2:ℂ) • Qatlib.Concepts.Execution.WorkspaceCP.compress
        (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q 0) 0 a n seed)
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q 0) k 0 a n τ)))
        (TaylorReferenceLCU.initialFrame (TaylorWeightedPolynomial.lengthTable p Q 0) 0 a n seed) -
      (1 : Matrix (Reg n) (Reg n) ℂ)‖ ≤ 4*(1/(2:ℝ)^k) := by
  have h := TaylorActualLCU.actual_normalized_taylor_error p Q 0 k a n hQpos hp τ
    (1 : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Matrix.unitaryGroup (Reg a × Reg n) ℂ).one_mem Qsrc
    (fun hK => False.elim (by omega)) seed
  have hz : TaylorActualLCU.taylorTarget p Q 0 a n τ
      (1 : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) seed = 1 := by
    simp [TaylorActualLCU.taylorTarget]
  rw [hz] at h
  exact h

end QuantumAlgorithmResearchTests.DenseHistoryTaylorLCURegression
