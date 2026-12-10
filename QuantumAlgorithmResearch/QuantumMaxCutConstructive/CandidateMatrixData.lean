import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseData
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original candidate matrix data in row-major order, with all stored fields.
These pure objects specify the physical producer interfaces; they do not
produce input words, arithmetic values or machine executions.
-/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
abbrev Parts := Fin 4 → Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac

def part (z plus minus : RedundantCayley.Gaussian) : Parts
  | 0 => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 plus.1 | 1 => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.1 plus.2
  | 2 => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 minus.1 | _ => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul z.2 minus.2
def encodeParts (f : Parts) : Bits :=
  RedundantGridTable.encode (f 0) ++ RedundantGridTable.encode (f 1) ++
  RedundantGridTable.encode (f 2) ++ RedundantGridTable.encode (f 3) ++
  RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 2)) ++ RedundantGridTable.encode (f 3) ++
  RedundantGridTable.encode (f 0) ++ RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg (f 1))
def firstIndex (r s t : ℕ) : Fin 3 → ℕ | 0 => s | 1 => r + t | _ => r
def secondIndex (t : ℕ) : Fin 3 → ℕ | 0 => 0 | 1 => 0 | _ => t
def originalInput (q r s t d : ℕ) : Bits :=
  natBits q ++ (natBits r ++ (natBits s ++ (natBits t ++ natBits d)))
def phaseInput (q r s t d : ℕ) (i : Fin 3) : Bits :=
  CayleyPhaseData.originalInput q (firstIndex r s t i) (secondIndex t i) d
def phase (q r s t d : ℕ) (i : Fin 3) : RedundantCayley.Gaussian :=
  CayleyPhaseData.model q (firstIndex r s t i) (secondIndex t i) d
def parts (q r s t d : ℕ) : Parts :=
  part (phase q r s t d 0) (phase q r s t d 1) (phase q r s t d 2)
def matrix (q r s t d : ℕ) (u v : Fin 2) : RedundantCayley.Gaussian :=
  let a := RedundantGridTable.scale (phase q r s t d 0).1 (phase q r s t d 1)
  let b := RedundantGridTable.scale (phase q r s t d 0).2 (phase q r s t d 2)
  if u = 0 then (if v = 0 then a else b)
  else if v = 0 then RedundantGridTable.negate (RedundantGridTable.conj b)
  else RedundantGridTable.conj a
def encode (q r s t d : ℕ) : Bits := encodeParts (parts q r s t d)

theorem encode_eq_entries (q r s t d : ℕ) : encode q r s t d =
    GaussianCodec.encode (matrix q r s t d 0 0) ++
    GaussianCodec.encode (matrix q r s t d 0 1) ++
    GaussianCodec.encode (matrix q r s t d 1 0) ++
    GaussianCodec.encode (matrix q r s t d 1 1) := by
  simp only [encode, encodeParts, parts, part, matrix, GaussianCodec.encode,
    RedundantGridTable.scale, RedundantGridTable.negate, RedundantGridTable.conj,
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Pair.neg, List.append_assoc]
  rfl

theorem matrix_eq_table (k d : ℕ) (i : PellRationalSelection.Triple k) (u v : Fin 2) :
    matrix (PellGateParameters.denominator k) i.1 i.2.1 i.2.2 d u v =
      RedundantGridTable.table k d i u v := by
  simp only [matrix, phase, firstIndex, secondIndex, CayleyPhaseData.model,
    RedundantGridTable.table, Nat.cast_add, Nat.cast_zero, sub_zero]

def initialBound (q r s t d : ℕ) : ℕ :=
  4 * (RedundantCayley.piBudget d + q + 2 * (r + s + t) + d + 9)
def phaseBound (q r s t d : ℕ) : ℕ := (initialBound q r s t d + 1) * 8 ^ (d + 3)
def width (q r s t d : ℕ) : ℕ := 2000 * (phaseBound q r s t d + q + r + s + t + d + 10)

theorem phase_bound (q r s t d : ℕ) (i : Fin 3) :
    RedundantCayley.PairBound (phaseBound q r s t d) (phase q r s t d i) := by
  have hb : CayleyInitData.pairBound q (firstIndex r s t i) (secondIndex t i) d ≤
      initialBound q r s t d := by
    fin_cases i <;> simp [firstIndex, secondIndex, CayleyInitData.pairBound,
      CayleyInitData.argBound, initialBound] <;> omega
  unfold phase
  rw [CayleyPhaseData.model_eq_loop]
  apply RedundantCayley.pair_mono (RedundantCayley.loop_bound
    (CayleyInitData.model_bound q (firstIndex r s t i) (secondIndex t i) d) (d + 3))
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hb 1)

theorem parts_bound (q r s t d : ℕ) (i : Fin 4) :
    Bound (2 * phaseBound q r s t d + 1) (parts q r s t d i) := by
  have hz := phase_bound q r s t d 0
  have hp := phase_bound q r s t d 1
  have hm := phase_bound q r s t d 2
  fin_cases i
  · simpa [parts, part, two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hp.1
  · simpa [parts, part, two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.1 hp.2
  · simpa [parts, part, two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hm.1
  · simpa [parts, part, two_mul] using Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hz.2 hm.2

theorem encodeParts_length {b : ℕ} {f : Parts} (h : ∀ i, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b (f i)) :
    (encodeParts f).length ≤ 64 * b + 96 := by
  have h0 := RedundantGridTable.encode_length (h 0)
  have h1 := RedundantGridTable.encode_length (h 1)
  have h2 := RedundantGridTable.encode_length (h 2)
  have h3 := RedundantGridTable.encode_length (h 3)
  have hn2 := RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (h 2))
  have hn1 := RedundantGridTable.encode_length (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.neg_bound (h 1))
  simp only [encodeParts, List.length_append]
  omega

private theorem nat_length (n : ℕ) : (natBits n).length ≤ 2 * n + 1 := by
  have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
  rw [natBits_length]
  omega

theorem input_length_bound (q r s t d : ℕ) : (originalInput q r s t d).length ≤ width q r s t d := by
  have hq := nat_length q
  have hr := nat_length r
  have hs := nat_length s
  have ht := nat_length t
  have hd := nat_length d
  simp only [originalInput, List.length_append]
  unfold width
  omega

theorem phaseInput_length_bound (q r s t d : ℕ) (i : Fin 3) :
    (phaseInput q r s t d i).length ≤ width q r s t d := by
  have hq := nat_length q
  have hr := nat_length r
  have hs := nat_length s
  have ht := nat_length t
  have hp := nat_length (r + t)
  have hd := nat_length d
  fin_cases i <;> simp [phaseInput, firstIndex, secondIndex, CayleyPhaseData.originalInput,
    PaidAngleInput.input, List.length_append, show (natBits 0).length = 1 from rfl]
  all_goals unfold width; omega

theorem phase_length_bound (q r s t d : ℕ) (i : Fin 3) :
    (GaussianCodec.encode (phase q r s t d i)).length ≤ width q r s t d := by
  have h := GaussianCodec.encode_length (phase_bound q r s t d i)
  unfold width
  omega

theorem output_length_bound (q r s t d : ℕ) : (encode q r s t d).length ≤ width q r s t d := by
  have h := encodeParts_length (parts_bound q r s t d)
  unfold encode width
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.CandidateMatrixData
