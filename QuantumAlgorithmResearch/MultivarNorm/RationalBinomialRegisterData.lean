module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Persistent bit-list registers in the root loop

No numeric encoding, decoding or division occurs inside the loop.
List/width control and boundary conversion costs are not Boolean-gate counts.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

structure BinomialRegisterTrial where
  bit : List Bool
  candidate : List Bool
  square : List Bool
  deriving DecidableEq, Repr

def BinomialRegisterTrial.decode (t : BinomialRegisterTrial) : BinomialSqrtTrial :=
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue t.bit,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue t.candidate,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue t.square⟩

/-- Keep the full carry and redundant high zeros; no hidden truncation or normalization. -/
def binomialRegisterRun (ns : List Bool) :
    ℕ → List Bool → List Bool → (List Bool × List BinomialRegisterTrial) × ℕ
  | 0, a, _ => ((a,[]),0)
  | k+1, a, p =>
    let b := p.tail
    let add := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd (max a.length b.length) a b false
    let mul := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitMul add.1 add.1
    let cmp := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitCompare (max mul.1.length ns.length) mul.1 ns true
    let r := binomialRegisterRun ns k (if cmp.1 then add.1 else a) b
    ((r.1.1,⟨b,add.1,mul.1⟩::r.1.2),add.2+mul.2+cmp.2+r.2)

/-- The input encoding is supplied once; the descending step is built directly as bits. -/
def binomialRegisterSqrt (ns : List Bool) : (List Bool × List BinomialRegisterTrial) × ℕ :=
  binomialRegisterRun ns ns.length [] (List.replicate ns.length false ++ [true])

/-- Numeric decoding occurs only after the complete bit-register run has returned. -/
def binomialRegisterRoot (n : ℕ) : (ℕ × List BinomialSqrtTrial) × ℕ :=
  let r := binomialRegisterSqrt n.bits
  ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1.1,r.1.2.map BinomialRegisterTrial.decode),r.2)

def binomialRegisterGateCap (w : ℕ) : ℕ := 11*(2*w+1)^2+20*(2*w+1)

def binomialRegisterWorkBound (traces : List (List BinomialSqrtTrial)) : ℕ :=
  (traces.map (fun xs => xs.length*binomialRegisterGateCap xs.length)).sum

end QuantumAlgorithmResearch.MultivarNorm
