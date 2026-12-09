import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData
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
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData

namespace QuantumAlgorithmResearchTests.PairWordDataRegression

-- Both independent producer inputs contain their original stored fields.
example {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    input u v N rho x y =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
        (RedundantGridTable.encode rho ++ (VectorNormRadiusData.encode x ++ VectorNormRadiusData.encode y)))) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val) ++
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (PairFrameJoinData.leftInput u N rho x) ++
          PairFrameJoinData.rightInput v N rho y)) := by
  rw [input_eq, schmidtInput_eq]

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    ReciprocalSchmidtResources.word u N rho x y =
        QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (onWire u (SchmidtReciprocalData.codes N rho x y)) ∧
    CnotFrameSuffixData.output u v hne N rho x y =
        QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (CnotFrameSuffixData.gates u v hne N rho x y) := producer_words u v hne N rho x y

-- The decoder yields the literal original raw-data pair at 1/N; the two
-- vector equalities are mathematical identities and do not supply any input.
example {d : ℕ} (X : Fin d → Fin 3 → ℚ) (u v : Fin d) (hne : u ≠ v)
    (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hx : X u = VectorNormRadiusData.values x)
    (hy : X v = VectorNormRadiusData.values y) :
    decodeWord d (output u v hne N rho x y) =
      some (ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v)) := by
  rw [executable_pairWord X u v hne N rho x y hx hy]
  exact decode_output u v hne N rho x y

-- The actual pair word executes the Schmidt prefix before the CNOT and frames.
example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit (gates u v hne N rho x y)) ψ =
      Run 1 (fixedCircuit (CnotFrameSuffixData.gates u v hne N rho x y))
        (Run 1 (fixedCircuit (onWire u (SchmidtReciprocalData.codes N rho x y))) ψ) :=
  fixedCircuit_run_append _ _ _

-- This tests the actual Schmidt and frame code guarantees, with the positive
-- gain and original two norm bounds visible at the consumer boundary.
example (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hgain : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    ‖SchmidtReciprocalData.phase N rho x y‖ = 1 ∧
    ‖oneWordMatrix (SchmidtReciprocalData.codes N rho x y) - SchmidtReciprocalData.phase N rho x y •
      UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
        (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖ < ζ ∧
    ‖ReciprocalFrameData.phase N rho x‖ = 1 ∧
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho x) - ReciprocalFrameData.phase N rho x •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < ζ ∧
    ‖ReciprocalFrameData.phase N rho y‖ = 1 ∧
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho y) - ReciprocalFrameData.phase N rho y •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < ζ :=
  three_frame_errors N rho x y ζ hN hρ hx hy hgain hζ

example {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hgain : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
    (gates u v hne N rho x y).length ≤ 864 * N + 1 ∧
    (output u v hne N rho x y).length ≤ (4 * d + 19) * (864 * N + 1) + 1 :=
  ⟨gates_length_le u v hne N rho x y hN hρ hx hy hgain,
    output_length_le u v hne N rho x y hN hρ hx hy hgain⟩

end QuantumAlgorithmResearchTests.PairWordDataRegression
