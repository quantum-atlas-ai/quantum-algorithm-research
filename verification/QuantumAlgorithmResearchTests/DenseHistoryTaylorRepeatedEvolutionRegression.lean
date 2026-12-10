import QuantumAlgorithmResearch.DenseHistory.TaylorRationalEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliChainNormalizationComparison
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Finite parameter producers, full coherent repeated output, and a concrete
same-H normalization comparison. None supplies a missing controlled source. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryTaylorRepeatedEvolutionRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorPrefixMasses TaylorStageAction TaylorRoutedStage TaylorReferenceLCU
open TaylorFrameReflection TaylorCoherentOAA
open scoped Classical Matrix.Norms.L2Operator

-- Empty repetition is truly empty, including all reflection and phase tags.
example {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) :
    TaylorCoherentRepeat.repeatWord word 0=[] := rfl

example (s r : ℕ) :
    (r:ℝ)*(1/(2:ℝ)^TaylorFiniteEvolution.jointPrecision s r)≤1/(2:ℝ)^s :=
  TaylorFiniteEvolution.repeated_dyadic_budget s r

-- At an integer threshold the actual floor-plus-one producer keeps the extra segment.
example : TaylorNativeSegments.count (3/2) (-7/3)=8 := by
  norm_num [TaylorNativeSegments.count,TaylorMagnitudeData.quotientNumerator]

example (U : ℚ) : TaylorNativeSegments.count U 0=1 :=
  TaylorNativeSegments.count_zero_time U

example (α T : ℚ) (s : ℕ) (hα : 0≤α) :
    TaylorFiniteEvolution.inputOK α α T s (TaylorRationalEvolution.repetitions α T)=true :=
  TaylorRationalEvolution.finite_check α T s hα

-- Same actual finite source program, all selected parameters, original total time.
set_option maxHeartbeats 800000 in
example (α T : ℚ) (s a n : ℕ) (hα : 0<α)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian) (hHnorm : ‖H‖≤(α:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix
      (Physical (width (TaylorRationalEvolution.table α T s)) (TaylorRationalEvolution.truncation α T s) a n)
      (Physical (width (TaylorRationalEvolution.table α T s)) (TaylorRationalEvolution.truncation α T s) a n) ℂ)
    (hsrc : ∀ hK : 0<TaylorRationalEvolution.truncation α T s,
      Qsrc=portOracle (width (TaylorRationalEvolution.table α T s))
        (TaylorRationalEvolution.truncation α T s) a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=((α:ℝ):ℂ)⁻¹ • H)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width (TaylorRationalEvolution.table α T s))
          (TaylorRationalEvolution.truncation α T s) a n Qsrc)
          (TaylorQueryInstructions.compile (TaylorRationalEvolution.instructions α T s a n seed)) *ᵥ
          (scratchFrame (width (TaylorRationalEvolution.table α T s))
            (TaylorRationalEvolution.truncation α T s) a n *ᵥ
            (initialFrame (TaylorRationalEvolution.table α T s)
              (TaylorRationalEvolution.truncation α T s) a n seed *ᵥ ψ)) -
        scratchFrame (width (TaylorRationalEvolution.table α T s))
          (TaylorRationalEvolution.truncation α T s) a n *ᵥ
          (initialFrame (TaylorRationalEvolution.table α T s)
            (TaylorRationalEvolution.truncation α T s) a n seed *ᵥ
            (hamiltonianEvolution H (T:ℝ) *ᵥ ψ)))‖ ≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ :=
  TaylorRationalEvolution.actual_hamiltonian_consumer α T s a n hα H hH hHnorm
    V hV Qsrc hsrc seed hcorner ψ

-- The mass comparison retains the same physical open-chain cut and original scale.
example (n R : ℕ) (h J : ℕ → ℝ) (hRn : R≤n) (α : ℝ)
    (hα : ‖FilteredEvolution.PauliChain.cut n R h J‖≤α) :
    FilteredEvolution.PauliChain.normalization R h J≤2*α :=
  PauliChainNormalizationComparison.normalization_le_twice_original_scale n R h J hRn α hα

example (h J : ℕ → ℝ) :
    FilteredEvolution.PauliChain.normalization 0 h J≤
      2*‖FilteredEvolution.PauliChain.cut 0 0 h J‖ :=
  PauliChainNormalizationComparison.normalization_le_twice_norm 0 0 h J (by omega)

end QuantumAlgorithmResearchTests.DenseHistoryTaylorRepeatedEvolutionRegression
