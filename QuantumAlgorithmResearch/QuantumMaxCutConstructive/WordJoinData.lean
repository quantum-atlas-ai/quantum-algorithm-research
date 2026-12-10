import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedBasisPreparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-!
# Canonical fixed-word joining data

The input frames the entire first encoded word and leaves the second one
unframed. The output replaces their two list-length headers by one header
for the sum and retains both payloads in order. These are data identities
and size bounds; they do not construct or charge a machine for this operation.
-/
set_option autoImplicit false

open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FixedGateExecution
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData

def payload {n : ℕ} (word : List (LocalGate n)) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  (word.map rawGate).flatMap rawGateCodec.encode

/-- A frame around the first complete list encoding, followed by the second. -/
def input (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits m ++ p) ++ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n ++ q)

def output (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (m + n) ++ (p ++ q)

theorem rawGate_bits (a b c : ℕ) :
    rawGateCodec.encode (a, b, c) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits a ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits b ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits c := by
  simp [rawGateCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.prod, natCodec, List.append_assoc]

theorem wordBits_eq_header_payload {n : ℕ} (word : List (LocalGate n)) :
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits word.length ++ payload word := by
  simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list, payload]

theorem payload_append {n : ℕ} (xs ys : List (LocalGate n)) :
    payload (xs ++ ys) = payload xs ++ payload ys := by
  simp [payload]

theorem wordBits_append {n : ℕ} (xs ys : List (LocalGate n)) :
    QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs ++ ys) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits (xs.length + ys.length) ++ (payload xs ++ payload ys) := by
  simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list, payload]

theorem input_words {n : ℕ} (xs ys : List (LocalGate n)) :
    input xs.length (payload xs) ys.length (payload ys) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs) ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys := by
  simp only [input, wordBits_eq_header_payload]

theorem output_words {n : ℕ} (xs ys : List (LocalGate n)) :
    output xs.length (payload xs) ys.length (payload ys) = QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs ++ ys) := by
  exact (wordBits_append xs ys).symm

theorem decode_output_words {n : ℕ} (xs ys : List (LocalGate n)) :
    decodeWord n (output xs.length (payload xs) ys.length (payload ys)) =
      some (xs ++ ys) := by
  rw [output_words]
  exact decodeWord_wordBits _

theorem wordBits_nil {n : ℕ} : QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ([] : List (LocalGate n)) = [false] := by
  rfl

theorem wordBits_ne_nil {n : ℕ} (word : List (LocalGate n)) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits word ≠ [] := by
  simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits, rawWordCodec, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.PrefixCodec.list, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits]

theorem parse_two_words {n : ℕ} (xs ys : List (LocalGate n)) (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    rawWordCodec.parse (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) =
      some (xs.map rawGate, QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) := by
  simpa only [QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits, List.append_assoc] using
    rawWordCodec.complete (xs.map rawGate) (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail)

theorem decode_two_words_rejects {n : ℕ} (xs ys : List (LocalGate n))
    (tail : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    decodeWord n (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits xs ++ QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits ys ++ tail) = none := by
  rw [List.append_assoc]
  apply decodeWord_rejects_trailing
  simp [wordBits_ne_nil]

theorem input_first_length_le (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits m ++ p).length ≤ (input m p n q).length := by
  simp only [input, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed, List.length_append]
  omega

theorem input_headers_length_le (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits m ++ Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n).length ≤ (input m p n q).length := by
  simp only [input, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed, List.length_append]
  omega

theorem output_length (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (output m p n q).length = 2 * (m + n).bits.length + 1 + p.length + q.length := by
  simp only [output, List.length_append, natBits_length]
  omega

/-- The merged representation is at most one bit longer than its framed input. -/
theorem output_length_le (m : ℕ) (p : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (n : ℕ) (q : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    (output m p n q).length ≤ (input m p n q).length + 1 := by
  have h := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.sum_bits_length m n
  simp only [output, input, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed, List.length_append, natBits_length]
  omega

theorem wordBits_join_length_le {n : ℕ} (xs ys : List (LocalGate n)) :
    (QuantumAlgorithmResearch.QuantumMaxCutConstructive.FiniteAlgorithmContract.wordBits (xs ++ ys)).length ≤ (4 * n + 19) * (xs.length + ys.length) + 1 := by
  simpa using FixedBasisPreparation.wordBits_length_le (xs ++ ys)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData
