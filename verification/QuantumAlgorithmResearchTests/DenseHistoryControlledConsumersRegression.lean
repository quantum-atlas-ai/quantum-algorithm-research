import QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution
import QuantumAlgorithmResearch.DenseHistory.PaidKnownReadout
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteEnvironmentEvolution
import QuantumAlgorithmResearch.DenseHistory.PauliFiniteZeroFrame
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual original-cut, physical-readout and entangled-environment consumers.
The desired controlled precision uses the explicitly more accurate base s+1;
the environment theorem retains base s. Neither consumer takes a source or
corner success certificate. Initialization coordinates do not assert resets.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryControlledConsumersRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open scoped Matrix.Norms.L2Operator

-- Both arbitrary coherent branches are retained on the actual base-(s+1) F.
example (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix
          (PauliFiniteControlledEvolution.accurateInstructions n R hRn T s h J) *ᵥ
        PauliFiniteControlledEvolution.inputState n R hRn T (s+1) h J ψ0 ψ1 -
        PauliFiniteControlledEvolution.inputState n R hRn T (s+1) h J ψ0
          (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ) *ᵥ ψ1))‖ ≤
      (1/(2 : ℝ)^s) * ‖toEuclidean_fromVec
        (PauliFiniteControlledEvolution.pairState ψ0 ψ1)‖ :=
  PauliFiniteControlledEvolution.accurate_original_output_error n R hRn T s h J ψ0 ψ1

-- Invert the emitted controller, retaining the same packet and frame as forward.
example (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (wordAdjoint
          (PauliFiniteControlledEvolution.accurateInstructions n R hRn T s h J)) *ᵥ
        PauliFiniteControlledEvolution.inputState n R hRn T (s+1) h J ψ0 ψ1 -
        PauliFiniteControlledEvolution.inputState n R hRn T (s+1) h J ψ0
          ((hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ))ᴴ *ᵥ ψ1))‖ ≤
      (1/(2 : ℝ)^s) * ‖toEuclidean_fromVec
        (PauliFiniteControlledEvolution.pairState ψ0 ψ1)‖ :=
  PauliFiniteControlledEvolution.accurate_original_inverse_output_error n R hRn T s h J ψ0 ψ1

-- Actual wire-zero probability on an all-zero seed, with paid preparation P.
example {N : ℕ} (P C : List (Instruction N)) (b : ℕ)
    (hP : reflectionLegal (P.map interpret)) (hC : reflectionLegal (C.map interpret)) :
    |PaidKnownReadout.probability P C (ZeroStr N) b false -
      (1 + (Qatlib.Foundations.PureStateMath.Inner (PaidKnownHadamard.preparedState P (ZeroStr N))
        (FiniteKnownControlWord.matrix C *ᵥ
          PaidKnownHadamard.preparedState P (ZeroStr N))).re)/2| ≤
      8*(FiniteKnownControlWhole.rotationCount C : ℝ)/(2 : ℝ)^b :=
  PaidKnownReadout.real_probability_error P C (ZeroStr N) b hP hC

-- Even with no old wire, the actual Hadamard preparation pays both H tags.
example (b : ℕ) : GateCount (reflectionCompile
    ((PaidKnownHadamard.instructions ([] : List (Instruction 0)) [] b).map interpret)) = 2 := rfl

-- Arbitrary entangled data/environment input, with the same original base s.
example (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s e : ℕ) (h J : ℕ → ℚ)
    (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg e)) :
    ‖toEuclidean_fromVec
      (reflectionProgramMatrix
          ((PauliFiniteEnvironmentEvolution.instructions n R hRn T s e h J).map interpret) *ᵥ
        (PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ Ψ) -
        PauliFiniteEnvironmentEvolution.environmentFrame n R hRn T s e h J *ᵥ
          (TensorGate (hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ))
            (1 : Matrix (Reg e) (Reg e) ℂ) *ᵥ Ψ))‖ ≤
      (1/(2 : ℝ)^s) * ‖toEuclidean_fromVec Ψ‖ :=
  PauliFiniteEnvironmentEvolution.original_output_error n R hRn T s e h J Ψ

-- Every non-data bit of the real initialization is zero; no output reset law.
example (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (d : Reg n) (i : Fin (PauliFiniteInputEvolution.wireCount n R hRn T s h J))
    (hi : ¬∃ j : Fin n, PauliFiniteZeroFrame.finiteDataWire n R hRn T s h J j = i) :
    PauliFiniteZeroFrame.finitePoint n R hRn T s h J d i = false :=
  PauliFiniteZeroFrame.finitePoint_nondata n R hRn T s h J d i hi

end QuantumAlgorithmResearchTests.DenseHistoryControlledConsumersRegression
