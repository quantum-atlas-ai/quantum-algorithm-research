import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairFrameJoinData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.UPMMacroAssembly
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ExecutableUPM
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.SchmidtReciprocalData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# CNOT followed by the two original pair frame words

The typed CNOT retains the actual control, target, and distinct-wire proof.
Its canonical bits and the following two frame words are data contracts; no
machine for their production or complete pair preparation is claimed here.
-/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData

abbrev Vec := VectorNormRadiusData.Vec

def cnotGates {d : ℕ} (u v : Fin d) (hne : u ≠ v) : List (LocalGate d) :=
  [Sum.inr ⟨(u, v), hne⟩]

def cnotInput {d : ℕ} (u v : Fin d) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val

def cnotOutput {d : ℕ} (u v : Fin d) (hne : u ≠ v) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (cnotGates u v hne)

/-- Original two independently presented child inputs. -/
def inputs {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (cnotInput u v) ++ PairFrameJoinData.inputs u v N rho x y

def gates {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    List (LocalGate d) := cnotGates u v hne ++ PairFrameJoinData.gates u v N rho x y

def output {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (gates u v hne N rho x y)

/-- This is an intermediate join input, not the producer input above. -/
def joinInput {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (cnotOutput u v hne) ++ PairFrameJoinData.output u v N rho x y

theorem cnotOutput_eq {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    cnotOutput u v hne = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 1 ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 7 ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val)) := by
  simp [cnotOutput, cnotGates, QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits, rawWordCodec, PrefixCodec.list,
    rawGateCodec, PrefixCodec.prod, natCodec, rawGate]

theorem decode_cnot {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    decodeWord d (cnotOutput u v hne) = some [Sum.inr ⟨(u, v), hne⟩] :=
  decodeWord_wordBits _

theorem cnotOutput_length {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    (cnotOutput u v hne).length = 12 + 2 * u.val.bits.length + 2 * v.val.bits.length := by
  have h1 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 1).length = 3 := by decide
  have h7 : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits 7).length = 7 := by decide
  simp only [cnotOutput_eq, List.length_append, h1, h7, natBits_length]
  omega

theorem cnotOutput_length_le {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    (cnotOutput u v hne).length ≤ 4 * d + 12 := by
  have hu := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le u.val).trans (Nat.le_of_lt u.isLt)
  have hv := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le v.val).trans (Nat.le_of_lt v.isLt)
  rw [cnotOutput_length]
  omega

theorem inputs_eq {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    inputs u v N rho x y = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (PairFrameJoinData.leftInput u N rho x) ++
        PairFrameJoinData.rightInput v N rho y) := by
  rfl

theorem joinInput_eq {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    joinInput u v hne N rho x y =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (cnotGates u v hne)) ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (PairFrameJoinData.gates u v N rho x y) := by
  rfl

theorem decode_output {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    decodeWord d (output u v hne N rho x y) = some (gates u v hne N rho x y) :=
  decodeWord_wordBits _

theorem cnot_macro_error {d : ℕ} (u v : Fin d) (hne : u ≠ v) :
    error (Sum.inr ⟨(u, v), hne⟩ : Macro d) = 0 := rfl

/-- The two actual frame codes meet the original tolerance whenever 1/N does;
the exact CNOT adds no approximation error. -/
theorem frame_errors_lt_tolerance (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hζ : 1 / (N : ℝ) ≤ ζ) :
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho x) - ReciprocalFrameData.phase N rho x •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))‖ < ζ ∧
    ‖oneWordMatrix (ReciprocalFrameData.codes N rho y) - ReciprocalFrameData.phase N rho y •
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < ζ :=
  PairFrameJoinData.frame_errors_lt_tolerance N rho x y ζ hN hρ hx hy hζ

/-- The CNOT is first, followed by the left and right frame on the actual
intermediate register state, including arbitrary spectator entanglement. -/
theorem run_output {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (ψ : QState (Fin d → Fin 2)) :
    Run 1 (fixedCircuit (gates u v hne N rho x y)) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit v
        (oneWordMatrix (ReciprocalFrameData.codes N rho y)))
        (ApplyGate (MatchingAugmentedSDP.embedOneQubit u
          (oneWordMatrix (ReciprocalFrameData.codes N rho x)))
          (ApplyGate (localMatrix (Sum.inr ⟨(u, v), hne⟩)) ψ)) := by
  rw [gates, fixedCircuit_run_append, PairFrameJoinData.run_output_frames]
  simp [cnotGates, fixedCircuit_eq_map, run_gate, run_nil]

/-- If the two frame entries of the original pair macro select these actual
reciprocal codes, this word is its exact compiled suffix. -/
theorem original_pair_program {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ)
    (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (codes : UPMMacroAssembly.Codes d)
    (phases : UPMMacroAssembly.Phases d)
    (hx : codes u (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))) =
      ReciprocalFrameData.codes N rho x)
    (hy : codes v (spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))) =
      ReciprocalFrameData.codes N rho y) :
    let a := RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x)
    let b := RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)
    program (UPMMacroAssembly.pairSteps codes phases a b u v hne) =
      onWire u (codes u (UPMMacroPreparation.schmidtGate
        (alignedPhase (spinorWedge (cartesianSpinor a) (cartesianSpinor b))))) ++
      gates u v hne N rho x y := by
  simp [UPMMacroAssembly.pairSteps, UPMMacroAssembly.mkOne, program, compiledWord,
    gates, cnotGates, PairFrameJoinData.gates, PairFrameJoinData.leftGates,
    PairFrameJoinData.rightGates, hx, hy]

/-- The executable raw-data pair uses this exact suffix at reciprocal
precision, after the Schmidt word selected from the same two vectors. -/
theorem executable_pairWord {d : ℕ} (X : Fin d → Fin 3 → ℚ) (u v : Fin d)
    (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hx : X u = VectorNormRadiusData.values x)
    (hy : X v = VectorNormRadiusData.values y) :
    ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v) =
      onWire u (SchmidtReciprocalData.codes N rho x y) ++ gates u v hne N rho x y := by
  simp [ExecutableUPM.pairWord, hne, hx, hy, gates, cnotGates,
    PairFrameJoinData.gates, PairFrameJoinData.leftGates, PairFrameJoinData.rightGates,
    SchmidtReciprocalData.codes_eq_schmidt, ReciprocalFrameData.codes_eq_frame, List.append_assoc]

theorem output_length_le {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y)) :
    (output u v hne N rho x y).length ≤ (4 * d + 19) * (576 * N + 1) + 1 := by
  have h := FixedBasisPreparation.wordBits_length_le (gates u v hne N rho x y)
  have hg := PairFrameJoinData.gates_length_le u v N rho x y hN hρ hx hy
  have hlen : (gates u v hne N rho x y).length ≤ 576 * N + 1 := by
    simp only [gates, cnotGates, List.length_append, List.length_singleton]
    omega
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * d + 19) hlen) 1)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData
