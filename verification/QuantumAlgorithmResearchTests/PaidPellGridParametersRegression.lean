import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellGridParameters
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Both original words arise in the same actual run from the runtime index.
-- No denominator, precision, count seed, multiplication or log is supplied.
example : ∃ (q H c coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))),
    0 < H ∧ 0 < c ∧ 0 < coef ∧ ∀ k : ℕ,
      Runs M (natBits k) (natBits (PellGateParameters.denominator k) ++
        natBits (Nat.clog 2 (18000 * (PellGateParameters.denominator k) ^ 2)))
        (coef * PaidPellGridParameters.sizeBudget H c k)
        (coef * PaidPellGridParameters.sizeBudget H c k) :=
  PaidPellGridParameters.raw_parameters

-- The N>0 domain restriction of the logarithm machine is discharged by the
-- proved original Pell recurrence, including its index-zero seed.
example (k : ℕ) : 0 < 18000 * (PellGateParameters.denominator k) ^ 2 := by
  exact Nat.mul_pos (by decide) (pow_pos (PellGateParameters.positive_and_range k).1 2)
