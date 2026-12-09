import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Iterating over exactly the original number of tokens gives the original
-- selected incumbent, including the original strict tie rule.
example (k : ℕ) (A : MatrixCodec.Matrix) :
    (PellScoredScanState.step k A)^[2 * (PellGateParameters.denominator k)^3]
      (PellScoredScanState.initial k) =
      (⟨RedundantPellSelection.selected k A, []⟩ : PellScoredScanState.State k) :=
  PellScoredScanState.initial_iteration k A

-- The same bound applies to every iteration, not a repeated substitution of
-- a one-step size estimate; it will bound the counted loop's trajectory sum.
example (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) (n : ℕ) :
    (PellScoredScanState.encode k A (((PellScoredScanState.step k A)^[n]) s)).length ≤
      3 * (MatrixCodec.encode A).length + 1 + (natBits k).length +
        PellScoredScanState.recordWidth (MatrixCodec.encode A).length (PellGateParameters.denominator k) +
        (s.pending.flatMap PaidPellIndexEnumeration.encodeIndex).length :=
  PellScoredScanState.encode_length_iterates k A s n

example (k : ℕ) (A : MatrixCodec.Matrix) (inc : PellRationalSelection.Index k) :
    (PellScoredScanState.step k A)^[9] (⟨inc, []⟩ : PellScoredScanState.State k) = ⟨inc, []⟩ := by
  apply Function.iterate_fixed
  rfl
