import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData

namespace QuantumAlgorithmResearchTests.WordJoinDataRegression

-- These are the actual external bits, including the frame on the first word.
example (m n : ℕ) (p q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    input m p n q = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits m ++ p) ++
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n ++ q) := rfl

example (m n : ℕ) (p q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    output m p n q = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (m + n) ++ (p ++ q) := rfl

example {n : ℕ} (xs ys : List (LocalGate n)) :
    input xs.length ((xs.map rawGate).flatMap rawGateCodec.encode)
      ys.length ((ys.map rawGate).flatMap rawGateCodec.encode) =
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs) ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys :=
  input_words xs ys

example {n : ℕ} (xs ys : List (LocalGate n)) :
    output xs.length ((xs.map rawGate).flatMap rawGateCodec.encode)
      ys.length ((ys.map rawGate).flatMap rawGateCodec.encode) = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs ++ ys) :=
  output_words xs ys

example {n : ℕ} (xs ys : List (LocalGate n)) :
    decodeWord n (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (xs.length + ys.length) ++
      (((xs.map rawGate).flatMap rawGateCodec.encode) ++
       ((ys.map rawGate).flatMap rawGateCodec.encode))) = some (xs ++ ys) := by
  change decodeWord n (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (xs.length + ys.length) ++
    (payload xs ++ payload ys)) = some (xs ++ ys)
  rw [← wordBits_append]
  exact decodeWord_wordBits _

-- The decoded combined word runs the second circuit after the first.
example {n : ℕ} (xs ys : List (LocalGate n)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    decodeWord n (output xs.length (payload xs) ys.length (payload ys)) = some (xs ++ ys) ∧
    Run 1 (fixedCircuit (xs ++ ys)) ψ =
      Run 1 (fixedCircuit ys) (Run 1 (fixedCircuit xs) ψ) :=
  ⟨decode_output_words xs ys, fixedCircuit_run_append xs ys ψ⟩

example {n : ℕ} (xs ys : List (LocalGate n)) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    rawWordCodec.parse (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) =
      some (xs.map rawGate, QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) := parse_two_words xs ys tail

example {n : ℕ} (xs ys : List (LocalGate n)) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    decodeWord n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) = none :=
  decode_two_words_rejects xs ys tail

example : QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ([] : List (LocalGate 0)) = [false] := wordBits_nil

example : decodeWord 0 [false] = some [] := by
  simpa only [wordBits_nil] using (decodeWord_wordBits ([] : List (LocalGate 0)))

-- Eight zero bits are not a zero-length suffix; the decoder rejects them.
example {n : ℕ} (xs : List (LocalGate n)) :
    decodeWord n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs ++ List.replicate 8 false) = none := by
  apply decodeWord_rejects_trailing
  decide

example : decodeWord 0 (List.replicate 8 false) = none := by decide

example (m n : ℕ) (p q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (m + n) ++ (p ++ q)).length ≤
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits m ++ p) ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n ++ q)).length + 1 :=
  output_length_le m p n q

example {n : ℕ} (xs ys : List (LocalGate n)) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs ++ ys)).length ≤ (4 * n + 19) * (xs.length + ys.length) + 1 :=
  wordBits_join_length_le xs ys

end QuantumAlgorithmResearchTests.WordJoinDataRegression
