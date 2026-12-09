import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianCodec
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPellSelection
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! Original row-major matrix codec: four Gaussian entries, each with its
real then imaginary fraction and all unreduced natural fields preserved. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
abbrev Matrix := RedundantPellSelection.Qubit
abbrev Bank := Bool × Bool × Bool × Bool
def idx (b : Bool) : Fin 2 := if b then 1 else 0
def coordinate (A : Matrix) (row col imag : Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 if imag then (A (idx row) (idx col)).2 else (A (idx row) (idx col)).1
def encode (A : Matrix) : Bits := GaussianCodec.encode (A 0 0) ++
 (GaussianCodec.encode (A 0 1) ++ (GaussianCodec.encode (A 1 0) ++ GaussianCodec.encode (A 1 1)))
def pairInput (A B : Matrix) : Bits := encode A ++ encode B
def bankValue (A B : Matrix) (k : Bank) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 coordinate (if k.1 then B else A) k.2.1 k.2.2.1 k.2.2.2

theorem encode_length {b : ℕ} {A : Matrix} (hA : RedundantPellSelection.MatrixBound b A) :
 (encode A).length ≤ 64*b+96 := by
 have h00 := GaussianCodec.encode_length (hA 0 0)
 have h01 := GaussianCodec.encode_length (hA 0 1)
 have h10 := GaussianCodec.encode_length (hA 1 0)
 have h11 := GaussianCodec.encode_length (hA 1 1)
 simp only [encode,List.length_append]
 omega

theorem encode_bound (A : Matrix) : RedundantPellSelection.MatrixBound (encode A).length A := by
 intro i j
 have h := GaussianCodec.encode_bound (A i j)
 have hl : (GaussianCodec.encode (A i j)).length ≤ (encode A).length := by
  fin_cases i <;> fin_cases j <;> simp [encode] <;> omega
 exact ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.1 hl,Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono h.2 hl⟩
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
