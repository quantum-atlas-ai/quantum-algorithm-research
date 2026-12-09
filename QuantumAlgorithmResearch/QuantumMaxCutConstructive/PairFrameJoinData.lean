import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalFrameResources
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Data contract for the adjacent frame words of one UPM pair

Both frame producers receive their own literal wire/N/rho/vector inputs. The
joined word contains the left frame first and the right frame second, exactly
as in the last two gates of the pair macro. This module proves data and
execution identities and accuracy bounds; it does not produce these inputs,
run the two machines, or claim a paid composition.
-/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData

abbrev Vec := VectorNormRadiusData.Vec

def leftInput {d : ℕ} (u : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  ReciprocalFrameResources.wireInput u.val N rho x

def rightInput {d : ℕ} (v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  ReciprocalFrameResources.wireInput v.val N rho y

/-- Two independently presented producer inputs; no graph-level source is implied. -/
def inputs {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (leftInput u N rho x) ++ rightInput v N rho y

def leftGates {d : ℕ} (u : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x : Vec) : List (LocalGate d) :=
  onWire u (ReciprocalFrameData.codes N rho x)

def rightGates {d : ℕ} (v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (y : Vec) : List (LocalGate d) :=
  onWire v (ReciprocalFrameData.codes N rho y)

def gates {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : List (LocalGate d) :=
  leftGates u N rho x ++ rightGates v N rho y

def output {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (gates u v N rho x y)

/-- The two inputs are the literal actual encodings used by the frame machine. -/
theorem inputs_eq {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    inputs u v N rho x y =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
        (RedundantGridTable.encode rho ++ VectorNormRadiusData.encode x))) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
        (RedundantGridTable.encode rho ++ VectorNormRadiusData.encode y))) := by
  rfl

/-- Only reciprocal precision is identified with the original rational
code selection; arbitrary larger tolerances do not imply code equality. -/
theorem gates_eq_reciprocal {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    gates u v N rho x y =
      onWire u (RationalFrameCoordinates.codes (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
        (VectorNormRadiusData.values x)) ++
      onWire v (RationalFrameCoordinates.codes (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
        (VectorNormRadiusData.values y)) := by
  simp only [gates, leftGates, rightGates, ReciprocalFrameData.codes_eq_frame]

/-- These are the two actual producer output tapes that a joining machine
would have to frame and consume. -/
theorem producer_words {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    ReciprocalFrameResources.word u N rho x = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (leftGates u N rho x) ∧
    ReciprocalFrameResources.word v N rho y = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (rightGates v N rho y) := by
  exact ⟨rfl, rfl⟩

theorem decode_output {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    decodeWord d (output u v N rho x y) = some (gates u v N rho x y) :=
  decodeWord_wordBits _

/-- The first frame acts before the second, even on arbitrary entangled input. -/
theorem run_output_gates {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit (gates u v N rho x y)) ψ =
      Run 1 (fixedCircuit (rightGates v N rho y))
        (Run 1 (fixedCircuit (leftGates u N rho x)) ψ) :=
  fixedCircuit_run_append _ _ _

theorem run_output_frames {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit (gates u v N rho x y)) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit v
        (oneWordMatrix (ReciprocalFrameData.codes N rho y)))
        (ApplyGate (MatchingAugmentedSDP.embedOneQubit u
          (oneWordMatrix (ReciprocalFrameData.codes N rho x))) ψ) := by
  rw [run_output_gates, leftGates, rightGates, run_onWire, run_onWire]

/-- Both original projective frame guarantees, on the actual emitted codes. -/
theorem frame_guarantees (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (‖ReciprocalFrameData.phase N rho x‖ = 1 ∧
      ‖oneWordMatrix (ReciprocalFrameData.codes N rho x) - ReciprocalFrameData.phase N rho x •
        spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < 1 / (N : ℝ) ∧
      (ReciprocalFrameData.codes N rho x).length < 288 * N) ∧
    (‖ReciprocalFrameData.phase N rho y‖ = 1 ∧
      ‖oneWordMatrix (ReciprocalFrameData.codes N rho y) - ReciprocalFrameData.phase N rho y •
        spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < 1 / (N : ℝ) ∧
      (ReciprocalFrameData.codes N rho y).length < 288 * N) :=
  ⟨ReciprocalFrameData.compile_frame N rho x hN hρ hx,
    ReciprocalFrameData.compile_frame N rho y hN hρ hy⟩

/-- A larger macro tolerance is a semantic bound on the same reciprocal
codes, not an identification with the code list selected at that tolerance. -/
theorem frame_errors_lt_tolerance (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho x) - ReciprocalFrameData.phase N rho x •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < ζ ∧
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho y) - ReciprocalFrameData.phase N rho y •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < ζ := by
  have h := frame_guarantees N rho x y hN hρ hx hy
  exact ⟨lt_of_lt_of_le h.1.2.1 hζ, lt_of_lt_of_le h.2.2.1 hζ⟩

theorem gates_length_le {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (gates u v N rho x y).length ≤ 576 * N := by
  have h := frame_guarantees N rho x y hN hρ hx hy
  simp only [gates, leftGates, rightGates, onWire, List.length_append, List.length_map]
  omega

theorem output_length_le {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (output u v N rho x y).length ≤ (4 * d + 19) * (576 * N) + 1 := by
  have h := FixedBasisPreparation.wordBits_length_le (gates u v N rho x y)
  have hg := gates_length_le u v N rho x y hN hρ hx hy
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * d + 19) hg) 1)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData
