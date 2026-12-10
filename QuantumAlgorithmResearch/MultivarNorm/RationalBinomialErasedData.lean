module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGcdData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
/-! # Value-only execution: no gate counters, division counters or saved root trials

The control widths and fuel are retained. This is source-level erasure, not a claim
that list operations or boundary conversions cost nothing on a machine.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialErased

def rootRun (ns : List Bool) : ℕ → List Bool → List Bool → List Bool
  | 0, a, _ => a
  | k+1, a, p =>
    let b := p.tail
    let c := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.add (max a.length b.length) a b false
    let s := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.mul c c
    rootRun ns k (if Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.compare (max s.length ns.length) s ns true then c else a) b

def root (n : ℕ) : ℕ :=
  let ns := n.bits
  Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue (rootRun ns ns.length [] (List.replicate ns.length false ++ [true]))

end QuantumAlgorithmResearch.MultivarNorm.BinomialErased
