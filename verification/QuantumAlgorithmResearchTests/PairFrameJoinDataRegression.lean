import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData

namespace QuantumAlgorithmResearchTests.PairFrameJoinDataRegression

-- Each frame producer receives its actual wire, reciprocal precision, rho,
-- and its own vector; this assertion does not construct either input tape.
example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    inputs u v N rho x y =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
        (RedundantGridTable.encode rho ++ VectorNormRadiusData.encode x))) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
        (RedundantGridTable.encode rho ++ VectorNormRadiusData.encode y))) :=
  inputs_eq u v N rho x y

-- This equality is specifically for 1/N, without equating codes at a
-- different tolerance that happens to be larger than 1/N.
example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    gates u v N rho x y =
      onWire u (RationalFrameCoordinates.codes (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
        (VectorNormRadiusData.values x)) ++
      onWire v (RationalFrameCoordinates.codes (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
        (VectorNormRadiusData.values y)) := gates_eq_reciprocal u v N rho x y

example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (onWire u (ReciprocalFrameData.codes N rho x) ++
      onWire v (ReciprocalFrameData.codes N rho y))) =
        some (onWire u (ReciprocalFrameData.codes N rho x) ++
          onWire v (ReciprocalFrameData.codes N rho y)) :=
  decode_output u v N rho x y

-- The second physical gate acts on the result of the first, including when
-- the input is entangled with other wires.
example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit (onWire u (ReciprocalFrameData.codes N rho x) ++
      onWire v (ReciprocalFrameData.codes N rho y))) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit v
        (oneWordMatrix (ReciprocalFrameData.codes N rho y)))
        (ApplyGate (MatchingAugmentedSDP.embedOneQubit u
          (oneWordMatrix (ReciprocalFrameData.codes N rho x))) ψ) :=
  run_output_frames u v N rho x y ψ

-- The original arbitrary tolerance is a semantic inequality, not an equality
-- between two independently selected opcode lists.
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho x) - ReciprocalFrameData.phase N rho x •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < ζ ∧
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho y) - ReciprocalFrameData.phase N rho y •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < ζ :=
  frame_errors_lt_tolerance N rho x y ζ hN hρ hx hy hζ

example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (onWire u (ReciprocalFrameData.codes N rho x) ++
      onWire v (ReciprocalFrameData.codes N rho y))).length ≤ (4 * d + 19) * (576 * N) + 1 :=
  output_length_le u v N rho x y hN hρ hx hy

end QuantumAlgorithmResearchTests.PairFrameJoinDataRegression
