import QuantumAlgorithmResearch.DenseHistory.DyadicPauliClockEvolution
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual coherent clock words, complete output and literal inverse.
These consumers retain both clock registers and all source/control leakage.
The common initialization frame is not a physical reset between pulses.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryCoherentClockRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory TaylorFiniteInstructions
open scoped Matrix.Norms.L2Operator

-- Equal bit indices in distinct clocks are distinct physical controls.
example {q : ℕ} (i j : Fin q) :
    (DyadicClockPulseFlow.guardOfControl (DyadicClockPulses.Control.both i j)).computeCost=15 :=
  DyadicClockPulseFlow.guard_computeCost (.both i j)

-- Complete actual output against the genuine shifted two-clock target.
example (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S T : ℚ) (h J : ℕ → ℚ)
    (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix
          (DyadicPauliClockEvolution.instructions n R hRn q s h J
            (DyadicClockPulses.shiftedPulses q S T)) *ᵥ
        (DyadicPauliClockEvolution.initialFrame n R hRn q s h J
          (DyadicClockPulses.shiftedPulses q S T) *ᵥ Ψ) -
        DyadicPauliClockEvolution.initialFrame n R hRn q s h J
          (DyadicClockPulses.shiftedPulses q S T) *ᵥ
            (DyadicPauliClockEvolution.shiftedTarget n R q S T h J *ᵥ Ψ))‖ ≤
      ((((q+1)^2+1:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ :=
  DyadicPauliClockEvolution.shifted_output_error n R hRn q s S T h J Ψ

-- The inverse is the adjoint of the same emitted primitive word and frame.
example (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S : ℚ) (h J : ℕ → ℚ)
    (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (wordAdjoint
          (DyadicPauliClockEvolution.instructions n R hRn q s h J
            (DyadicClockPulses.primitivePulses q S))) *ᵥ
        (DyadicPauliClockEvolution.initialFrame n R hRn q s h J
          (DyadicClockPulses.primitivePulses q S) *ᵥ Ψ) -
        DyadicPauliClockEvolution.initialFrame n R hRn q s h J
          (DyadicClockPulses.primitivePulses q S) *ᵥ
            ((DyadicPauliClockEvolution.primitiveTarget n R q S h J)ᴴ *ᵥ Ψ))‖ ≤
      ((((q+1)^2:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ :=
  DyadicPauliClockEvolution.primitive_inverse_output_error n R hRn q s S h J Ψ

-- An empty finite pulse table emits no gates even at zero physical data width.
example (q s : ℕ) (h J : ℕ → ℚ) :
    DyadicPauliClockEvolution.instructions 0 0 (Nat.le_refl 0) q s h J []=[] := rfl

-- The common frame has physical zero flag and AND wires outside the work pool.
example (P n k : ℕ) (d : Reg n) (c : Reg k) (t : Fin 2) :
    PredicatePauliSharedFrame.globalPoint P n k d c (Fin.natAdd (P+n+k) t)=false :=
  PredicatePauliSharedFrame.globalPoint_tail P n k d c t

-- Every query direction and known tag is preserved by the verified runtime replacement.
example {N : ℕ} (word : List (TaylorQueryInstructions.Instruction N)) (r : ℕ) :
    TaylorCoherentRepeat.repeatWord word r = TaylorCoherentRepeat.repeatWordLinear word r :=
  congrFun (congrFun (congrFun TaylorCoherentRepeat.repeatWord_eq_repeatWordLinear N) word) r

end QuantumAlgorithmResearchTests.DenseHistoryCoherentClockRegression
