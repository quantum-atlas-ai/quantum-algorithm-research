module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCeilData
/-! # Width-bounded Boolean Euclid and actual fraction reduction

Two Euclidean divisions form one fuel step. All numeric registers remain bits;
lengths, counters, list operations and boundary conversion are not Boolean gates.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm


def binomialGcdGateCap (w : ℕ) : ℕ := w*(44*w^2+2*w)


end QuantumAlgorithmResearch.MultivarNorm
