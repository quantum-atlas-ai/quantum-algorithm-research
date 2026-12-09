import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixCodec
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Original row-major four-Gaussian ABI, retaining all 32 natural fields.
example (A : RedundantPellSelection.Qubit) : MatrixCodec.encode A =
    GaussianCodec.encode (A 0 0) ++ (GaussianCodec.encode (A 0 1) ++
      (GaussianCodec.encode (A 1 0) ++ GaussianCodec.encode (A 1 1))) := rfl
example (A B : RedundantPellSelection.Qubit) : MatrixCodec.pairInput A B =
    MatrixCodec.encode A ++ MatrixCodec.encode B := rfl
example (A : RedundantPellSelection.Qubit) : MatrixCodec.coordinate A false true false = (A 0 1).1 := rfl
example (A : RedundantPellSelection.Qubit) : MatrixCodec.coordinate A true false true = (A 1 0).2 := rfl
example (A B : RedundantPellSelection.Qubit) : MatrixCodec.bankValue A B (false,true,true,false) = (A 1 1).1 := rfl
example (A B : RedundantPellSelection.Qubit) : MatrixCodec.bankValue A B (true,false,false,true) = (B 0 0).2 := rfl
example {b : ℕ} {A : RedundantPellSelection.Qubit} (h : RedundantPellSelection.MatrixBound b A) :
    (MatrixCodec.encode A).length ≤ 64*b+96 := MatrixCodec.encode_length h
example (A : RedundantPellSelection.Qubit) :
    RedundantPellSelection.MatrixBound (MatrixCodec.encode A).length A := MatrixCodec.encode_bound A
