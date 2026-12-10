module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDilationData
/-! # Executable rational sphere data for scalar Julia gates

Only the complex interpretation is noncomputable. The finite output uses
integer square root and rational arithmetic, including singular boundaries.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def binomialScalarLower (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  rationalBinomialSqrtDown (1-rationalBinomialComplexSquare c) N

def binomialScalarDenom (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  (1+binomialScalarLower c N)^2 + rationalBinomialComplexSquare c

def binomialScalarSphere (c : ℚ × ℚ) (N : ℕ) : ℚ × ℚ × ℚ :=
  let s := binomialScalarLower c N
  let L := binomialScalarDenom c N
  (2*(1+s)*c.1/L, 2*(1+s)*c.2/L, ((1+s)^2-rationalBinomialComplexSquare c)/L)

def binomialScalarTable (c : ℚ × ℚ) (N : ℕ) : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
  let v := binomialScalarSphere c N
  !![(v.1,v.2.1),(v.2.2,0); (v.2.2,0),(-v.1,v.2.1)]

noncomputable def binomialScalarGate (c : ℚ × ℚ) (N : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (binomialScalarTable c N).map rationalBinomialComplex

def binomialScalarErrorSquare (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  1-rationalBinomialComplexSquare c-binomialScalarLower c N^2

def binomialScalarPrecisionGrid (η : ℚ) : ℕ := ⌈12/η^2⌉₊+1

end QuantumAlgorithmResearch.MultivarNorm
