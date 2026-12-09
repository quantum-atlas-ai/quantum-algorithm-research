import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RetainedRitzPipelineData
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# Initial Ritz coefficient labels for the actual forming graph

Only L, W and K are supplied as word labels. Numerator and denominator are
formed by the actual bilinear/square/shift/division graph. Preparing the original
coefficient inputs and dispatching the zero coarse branch remain separate.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
set_option autoImplicit false

def q1FormingCoefficients (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) (s : Fin 16) : ℤ :=
  if h : s.val < 3 then L i ⟨s.val,h⟩
  else if h' : s.val < 12 then W ⟨(s.val-3)/3,by omega⟩ ⟨(s.val-3)%3,Nat.mod_lt _ (by decide)⟩
  else if h'' : s.val < 15 then L k ⟨s.val-12,by omega⟩ else K

def q1FormedQuotientInput (w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (i k : Fin 2 × Fin 2) : Reg (16*(w+1)) :=
  booleanWordBilinearInput w (fun s =>
    Fin.snoc (booleanWordEncode w (q1FormingCoefficients K L W i k s).natAbs)
      (decide (q1FormingCoefficients K L W i k s < 0)))

def q1FormedQuotientKernel (w : ℕ) (K : ℤ) (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ)
    (W : Matrix (Fin 3) (Fin 3) ℤ) (d b : ℕ) (i k : Fin 2 × Fin 2) : ℤ :=
  booleanWordBilinearQuotientValue w b d (q1FormedQuotientInput w K L W i k)

def q1AngleFormingWidth (N B d : ℕ) : ℕ := max (2*(2*N.size+B+7)+3) (d+1)

def q1AngleFormedQuotientKernel (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) : ℤ :=
  let L := q1AngleRitzLiftScan N j l B
  let P := q1AnglePipelineInverseScan N j l B d
  q1FormedQuotientKernel (q1AngleFormingWidth N B d) L.denominator L.entries P.entries d b i k

end QuantumAlgorithmResearch.RitzQuantumAccess
