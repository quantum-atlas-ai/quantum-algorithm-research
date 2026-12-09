import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualBasisPreparation
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualAllCoinHybridEnergy
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatisticsDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Executed fixed X words prepare the actual basis coins

The generator is computable finite list recursion over public wire indices.
It emits only the existing X opcode, executes from the original all-zero
input and exactly produces the same basisPath as the actual n-bit source.
At most n elementary gates and zero queries are proved. This is a gate-count
bound, not yet the total bit/space cost of the uniform output machine.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
open FixedGateExecution ActualBasisPreparation FiniteSamplingEnergy FiniteAlgorithmContract
open ActualAllCoinHybridEnergy ActualSingletonHybridEnergy

/-- No gate is emitted for a zero source bit. -/
def wireWord {n : ℕ} (bits : Reg n) (w : Fin n) : List (LocalGate n) :=
  if bits w then [.inl (.x, w)] else []

def onWires {n : ℕ} (bits : Reg n) : List (Fin n) → List (LocalGate n)
  | [] => []
  | w :: rest => wireWord bits w ++ onWires bits rest

def basisWord {n : ℕ} (bits : Reg n) : List (LocalGate n) := onWires bits (List.finRange n)

/-- Computable canonical bit output for the actual X word. -/
def basisOutput {n : ℕ} (bits : Reg n) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits := FiniteAlgorithmContract.wordBits (basisWord bits)

theorem onWires_length {n : ℕ} (bits : Reg n) (wires : List (Fin n)) :
    (onWires bits wires).length ≤ wires.length := by
  induction wires with
  | nil => simp [onWires]
  | cons w rest ih =>
    cases hb : bits w <;> simp [onWires, wireWord, hb] <;> omega

theorem basisWord_length {n : ℕ} (bits : Reg n) : (basisWord bits).length ≤ n := by
  simpa [basisWord] using onWires_length bits (List.finRange n)

noncomputable section

theorem localMatrix_x_ket {n : ℕ} (w : Fin n) (x : Reg n) :
    ApplyGate (localMatrix (.inl (.x, w))) (Qatlib.Foundations.PureStateMath.Ket (registerEquiv n x)) =
      Qatlib.Foundations.PureStateMath.Ket (registerEquiv n (Function.update x w (!(x w)))) := by
  rw [← registerEquiv_ket]
  change ApplyGate (relabelGate (registerEquiv n) (wireGate n w PauliX))
    (relabelState (registerEquiv n) (Qatlib.Foundations.PureStateMath.Ket x)) = _
  rw [applyGate_relabelGate]
  have hx : ApplyGate (wireGate n w PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x w (!(x w))) := by
    rw [applyGate_wireGate_ket]
    cases hb : x w <;> simp [PauliX, permMatrix]
  rw [hx, registerEquiv_ket]

theorem run_wireWord_zero {n : ℕ} (bits : Reg n) (w : Fin n) (x : Reg n) (hx : x w = false) :
    Run 1 (fixedCircuit (wireWord bits w)) (Qatlib.Foundations.PureStateMath.Ket (registerEquiv n x)) =
      Qatlib.Foundations.PureStateMath.Ket (registerEquiv n (Function.update x w (bits w))) := by
  cases hb : bits w
  · have hu : Function.update x w false = x := by rw [← hx]; exact Function.update_eq_self w x
    simp [wireWord, hb, fixedCircuit_eq_map, hu]
  · simp only [wireWord, hb, ↓reduceIte, fixedCircuit_eq_map, List.map_cons, List.map_nil,
      run_gate, run_nil]
    rw [localMatrix_x_ket, hx]
    rfl

/-- A distinct zero input wire is written once, so no source bit is toggled
again by a repeated occurrence later in the actual list. -/
theorem run_onWires {n : ℕ} (bits : Reg n) (wires : List (Fin n))
    (hdup : wires.Nodup) (x : Reg n) (hx : ∀ w ∈ wires, x w = false) :
    Run 1 (fixedCircuit (onWires bits wires)) (Qatlib.Foundations.PureStateMath.Ket (registerEquiv n x)) =
      Qatlib.Foundations.PureStateMath.Ket (registerEquiv n (fun v => if v ∈ wires then bits v else x v)) := by
  induction wires generalizing x with
  | nil => simp [onWires, fixedCircuit_eq_map]
  | cons w rest ih =>
    rcases List.nodup_cons.mp hdup with ⟨hw, hrest⟩
    have hy : ∀ v ∈ rest, (Function.update x w (bits w)) v = false := by
      intro v hv
      have hvw : v ≠ w := by intro he; subst v; exact hw hv
      rw [Function.update_of_ne hvw]
      exact hx v (List.mem_cons_of_mem _ hv)
    rw [onWires, fixedCircuit_run_append, run_wireWord_zero bits w x (hx w (by simp)),
      ih hrest _ hy]
    apply congrArg (fun z : Reg n => Qatlib.Foundations.PureStateMath.Ket (registerEquiv n z))
    funext v
    by_cases hvw : v = w
    · subst v
      simp [hw]
    · simp [hvw]

theorem executeState_basisWord {n : ℕ} (bits : Reg n) :
    executeState (basisWord bits) = Qatlib.Foundations.PureStateMath.Ket (labelEquiv n bits) := by
  have h := run_onWires bits (List.finRange n) (List.nodup_finRange n)
    (fun _ => false) (by simp)
  have heq : registerEquiv n bits = labelEquiv n bits := by
    funext w
    change boolEquivFin2 (bits w) = finTwoEquiv.symm (bits w)
    cases bits w <;> rfl
  have hzero : registerEquiv n (fun _ => false) = (fun _ => (0 : Fin 2)) := by
    funext w
    rfl
  simpa only [executeState, basisWord, List.mem_finRange, ↓reduceIte, heq, hzero] using h

theorem executeDensity_basisWord {n : ℕ} (bits : Reg n) :
    executeDensity (basisWord bits) = basisPath bits := by
  rw [executeDensity, executeState_basisWord]
  congr 1
  funext x
  simp [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]

theorem basisWord_counts {n : ℕ} (bits : Reg n) :
    QueryCount (fixedCircuit (basisWord bits)) = 0 ∧
      GateCount (fixedCircuit (basisWord bits)) ≤ n :=
  ⟨(fixedCircuit_counts _).1, (fixedCircuit_counts _).2.1.trans_le (basisWord_length bits)⟩

/-- The actual X-word outputs realize the exact basis-coin density average. -/
theorem average_executeDensity_basisWord (n : ℕ) :
    fairBitAverageDensity n (fun bits => executeDensity (basisWord bits)) =
      (MatchingAugmentedSDP.maximallyMixedProductState : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  simp_rw [executeDensity_basisWord]
  exact average_basisPath n

/-- A static size bound on actual canonical records; it is not a runtime
certificate for a serializer or for the rejecting decoder. -/
theorem rawGateCodec_length_le {n : ℕ} (g : LocalGate n) :
    (rawGateCodec.encode (rawGate g)).length ≤ 4 * n + 17 := by
  have hb (v : Fin n) : v.val.bits.length ≤ n :=
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le v.val).trans (Nat.le_of_lt v.isLt)
  cases g with
  | inl p =>
    rcases p with ⟨op, w⟩
    have ht : (opcodeNumber op).bits.length ≤ 7 :=
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le _).trans (by cases op <;> decide)
    have hw := hb w
    simp only [rawGate, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, List.length_append, natBits_length]
    have hz : (0 : ℕ).bits.length = 0 := rfl
    rw [hz]
    omega
  | inr p =>
    have hu := hb p.val.1
    have hv := hb p.val.2
    have ht : (7 : ℕ).bits.length ≤ 7 := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le 7
    simp only [rawGate, rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, List.length_append, natBits_length]
    omega

/-- Every typed fixed word has a polynomial-size canonical output tape. -/
theorem wordBits_length_le {n : ℕ} (word : List (LocalGate n)) :
    (FiniteAlgorithmContract.wordBits word).length ≤ (4 * n + 19) * word.length + 1 := by
  have hflat : ((word.map rawGate).flatMap rawGateCodec.encode).length ≤
      (4 * n + 17) * word.length := by
    induction word with
    | nil => simp
    | cons g rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have hg := rawGateCodec_length_le g
      nlinarith
  have he : (FiniteAlgorithmContract.wordBits word).length = (_root_.Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits word.length).length +
      ((word.map rawGate).flatMap rawGateCodec.encode).length := by
    simp [FiniteAlgorithmContract.wordBits, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list]
  rw [he, natBits_length]
  have hlen := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le word.length
  nlinarith


theorem decode_basisOutput {n : ℕ} (bits : Reg n) :
    decodeWord n (basisOutput bits) = some (basisWord bits) := decodeWord_wordBits _

theorem basisOutput_length_le {n : ℕ} (bits : Reg n) :
    (basisOutput bits).length ≤ (4 * n + 19) * n + 1 :=
  (wordBits_length_le (basisWord bits)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (basisWord_length bits)) 1)

/-- The paid unary width is included in this input-size bound. -/
theorem decoderInput_basisOutput_length_le {n : ℕ} (bits : Reg n) :
    (decoderInput n (basisOutput bits)).length ≤ (4 * n + 20) * n + 2 := by
  have h := basisOutput_length_le bits
  simp only [decoderInput, List.length_append, List.length_replicate, List.length_singleton]
  nlinarith

theorem decoded_basisOutput_density {n : ℕ} (bits : Reg n) :
    executeDensity (decodedWord n (basisOutput bits)) = basisPath bits := by
  simp only [decodedWord, decode_basisOutput, Option.getD_some]
  exact executeDensity_basisWord bits

/-- The written bits decode and execute to the very fallback path selected
from the same complete four-block fair-bit source. -/
theorem actual_fallback_gate_output {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (T rho xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ)
    (jSolver : Reg (3 * n * b) → GeneralGraphStateRounding.GraphMatchingIndex src dst) (a d : ℕ)
    (bits : Reg (3 * n * b + a + n * d + n))
    (hf : ActualGaussianProjection.fallbackNeeded T N K hN b Bhat
      ((tripleEquiv (3 * n * b) a (n * d)) ((pairEquiv (3 * n * b + a + n * d) n bits).1)).1 rho = true) :
    let basis := (pairEquiv (3 * n * b + a + n * d) n bits).2
    executeDensity (decodedWord n (basisOutput basis)) =
      allCoinFlatTarget src dst T rho xi omega N K hN b s Bhat jSolver a d bits ∧
      QueryCount (fixedCircuit (basisWord basis)) = 0 ∧
      GateCount (fixedCircuit (basisWord basis)) ≤ n ∧
      (basisOutput basis).length ≤ (4 * n + 19) * n + 1 := by
  intro basis
  refine ⟨?_, (basisWord_counts basis).1, (basisWord_counts basis).2, basisOutput_length_le basis⟩
  rw [decoded_basisOutput_density]
  simp only [allCoinFlatTarget, allCoinTargetDensity, hf, ↓reduceIte]
  rfl

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
