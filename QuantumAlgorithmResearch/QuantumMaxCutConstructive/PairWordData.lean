import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CnotFrameSuffixData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ReciprocalSchmidtResources
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Original executable pair word at reciprocal precision

The inputs are separately encoded Schmidt and CNOT/frame producer inputs.
They deliberately retain duplicated wire, precision, rho and vector fields.
This module proves data identities and conditional guarantees; it does not
construct the shared graph-level source or compose the producer machines.
-/
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData

abbrev Vec := VectorNormRadiusData.Vec

def schmidtInput {d : ℕ} (u : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  ReciprocalSchmidtResources.wireInput u.val N rho x y

def suffixInput {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  CnotFrameSuffixData.inputs u v N rho x y

def input {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (schmidtInput u N rho x y) ++ suffixInput u v N rho x y

def schmidtGates {d : ℕ} (u : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) : List (LocalGate d) :=
  onWire u (SchmidtReciprocalData.codes N rho x y)

def gates {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    List (LocalGate d) := schmidtGates u N rho x y ++ CnotFrameSuffixData.gates u v hne N rho x y

def output {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (gates u v hne N rho x y)

/-- The left input is the literal original reciprocal Schmidt producer input. -/
theorem schmidtInput_eq {d : ℕ} (u : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    schmidtInput u N rho x y = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits N ++
      (RedundantGridTable.encode rho ++ (VectorNormRadiusData.encode x ++ VectorNormRadiusData.encode y))) := by
  rfl

theorem input_eq {d : ℕ} (u v : Fin d) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    input u v N rho x y = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (schmidtInput u N rho x y) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits u.val ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits v.val) ++
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (PairFrameJoinData.leftInput u N rho x) ++
          PairFrameJoinData.rightInput v N rho y)) := by
  rfl

/-- Both child output tapes are exactly the words that the joiner must use. -/
theorem producer_words {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    ReciprocalSchmidtResources.word u N rho x y = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (schmidtGates u N rho x y) ∧
    CnotFrameSuffixData.output u v hne N rho x y = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (CnotFrameSuffixData.gates u v hne N rho x y) := by
  exact ⟨rfl, rfl⟩

/-- Exact identity for the actual original pair word at precision 1/N.
No equality of selected words at a different tolerance is asserted. -/
theorem executable_pairWord {d : ℕ} (X : Fin d → Fin 3 → ℚ) (u v : Fin d)
    (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hx : X u = VectorNormRadiusData.values x)
    (hy : X v = VectorNormRadiusData.values y) :
    ExecutableUPM.pairWord X (1 / (N : ℚ)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho) (u, v) = gates u v hne N rho x y :=
  CnotFrameSuffixData.executable_pairWord X u v hne N rho x y hx hy

theorem decode_output {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) :
    decodeWord d (output u v hne N rho x y) = some (gates u v hne N rho x y) :=
  decodeWord_wordBits _

/-- The actual Schmidt code has its original reciprocal quality only on the
nonnegative-gain branch and under both original norm lower bounds. -/
theorem schmidt_guarantees (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hgain : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
    ‖SchmidtReciprocalData.phase N rho x y‖ = 1 ∧
    ‖oneWordMatrix (SchmidtReciprocalData.codes N rho x y) - SchmidtReciprocalData.phase N rho x y •
      UPMMacroPreparation.schmidtGate (RationalSchmidtCoordinates.targetPhase
        (VectorNormRadiusData.values x) (VectorNormRadiusData.values y))‖ < 1 / (N : ℝ) ∧
    (SchmidtReciprocalData.codes N rho x y).length < 288 * N :=
  SchmidtReciprocalData.compile_schmidt N rho x y hN hρ hx hy hgain

/-- All three projective errors refer to the actual reciprocal code words.
The exact CNOT contributes no additional approximation error. -/
theorem three_frame_errors (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec) (ζ : ℝ)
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
      spinorFrame (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y))‖ < ζ := by
  have hs := schmidt_guarantees N rho x y hN hρ hx hy hgain
  have hf := PairFrameJoinData.frame_guarantees N rho x y hN hρ hx hy
  exact ⟨hs.1, lt_of_lt_of_le hs.2.1 hζ, hf.1.1, lt_of_lt_of_le hf.1.2.1 hζ,
    hf.2.1, lt_of_lt_of_le hf.2.2.1 hζ⟩

theorem gates_length_le {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hgain : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
    (gates u v hne N rho x y).length ≤ 864 * N + 1 := by
  have hs := (schmidt_guarantees N rho x y hN hρ hx hy hgain).2.2
  have hf := PairFrameJoinData.gates_length_le u v N rho x y hN hρ hx hy
  simp only [gates, schmidtGates, CnotFrameSuffixData.gates, CnotFrameSuffixData.cnotGates,
    List.length_append, List.length_singleton, onWire, List.length_map]
  omega

theorem output_length_le {d : ℕ} (u v : Fin d) (hne : u ≠ v) (N : ℕ) (rho : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (x y : Vec)
    (hN : 0 < N) (hρ : 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho)
    (hx : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values x))
    (hy : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value rho ^ 2 / 4 ≤ RationalDirectionIntervals.rationalNormSq (VectorNormRadiusData.values y))
    (hgain : 0 ≤ WholeGraphMatchingEnergy.cardExcessGain (WholeGraphMatchingEnergy.blochInner
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values x))
      (RationalDirectionIntervals.exactDirection (VectorNormRadiusData.values y)))) :
    (output u v hne N rho x y).length ≤ (4 * d + 19) * (864 * N + 1) + 1 := by
  have h := FixedBasisPreparation.wordBits_length_le (gates u v hne N rho x y)
  have hg := gates_length_le u v hne N rho x y hN hρ hx hy hgain
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * d + 19) hg) 1)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PairWordData
