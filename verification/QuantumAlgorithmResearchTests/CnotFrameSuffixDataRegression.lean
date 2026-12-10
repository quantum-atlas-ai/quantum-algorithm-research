import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData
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
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData

namespace QuantumAlgorithmResearchTests.CnotFrameSuffixDataRegression

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits [Sum.inr ⟨(u, v), hne⟩] = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 1 ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 7 ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val)) :=
  cnotOutput_eq u v hne

-- Control zero and target one encode differently from the reverse direction;
-- the one-record header and tag are present in the actual bit string.
example : cnotOutput (0 : Fin 2) (1 : Fin 2) (by decide) =
    [true, false, true, true, true, true, false, true, true, true,
      false, true, false, true] := by decide

example : decodeWord 2
    [true, false, true, true, true, true, false, true, true, true,
      false, true, false, true] = some [Sum.inr ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩] := by
  decide

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits [Sum.inr ⟨(u, v), hne⟩]).length =
      12 + 2 * u.val.bits.length + 2 * v.val.bits.length := cnotOutput_length u v hne

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits [Sum.inr ⟨(u, v), hne⟩]).length ≤ 4 * d + 12 := cnotOutput_length_le u v hne

-- This framed pair is the raw producer input, not an already produced output.
example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    inputs u v N rho x y = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (PairFrameJoinData.leftInput u N rho x) ++
        PairFrameJoinData.rightInput v N rho y) := inputs_eq u v N rho x y

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    decodeWord d (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y)) =
      some ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y) :=
  decode_output u v hne N rho x y

-- ApplyGate nesting explicitly checks CNOT then left frame then right frame.
example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y)) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit v
        (oneWordMatrix (ReciprocalFrameData.codes N rho y)))
        (ApplyGate (MatchingAugmentedSDP.embedOneQubit u
          (oneWordMatrix (ReciprocalFrameData.codes N rho x)))
          (ApplyGate (localMatrix (Sum.inr ⟨(u, v), hne⟩)) ψ)) :=
  run_output u v hne N rho x y ψ

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    error (Sum.inr ⟨(u, v), hne⟩ : Macro d) = 0 := cnot_macro_error u v hne

-- Consume the real pair macro without supplying a Schmidt implementation.
example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (codes : UPMMacroAssembly.Codes d) (phases : UPMMacroAssembly.Phases d)
    (hx : codes u (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))) =
      ReciprocalFrameData.codes N rho x)
    (hy : codes v (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) =
      ReciprocalFrameData.codes N rho y) :
    let a := RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)
    let b := RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)
    program (UPMMacroAssembly.pairSteps codes phases a b u v hne) =
      onWire u (codes u (UPMMacroPreparation.schmidtGate
        (alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b))))) ++
      ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y) :=
  original_pair_program u v hne N rho x y codes phases hx hy

-- Literal consumer: the executable pair word at 1/N begins with the
-- reciprocal Schmidt word and continues with exactly this suffix.
example {d : ℕ} (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (hne : u ≠ v)
    (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hx : X u = VectorNormRadiusData.values x)
    (hy : X v = VectorNormRadiusData.values y) :
    ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v) =
      onWire u (SchmidtReciprocalData.codes N rho x y) ++
        ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y) :=
  executable_pairWord X u v hne N rho x y hx hy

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

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ([Sum.inr ⟨(u, v), hne⟩] ++ PairFrameJoinData.gates u v N rho x y)).length ≤
      (4 * d + 19) * (576 * N + 1) + 1 :=
  output_length_le u v hne N rho x y hN hρ hx hy

end QuantumAlgorithmResearchTests.CnotFrameSuffixDataRegression
