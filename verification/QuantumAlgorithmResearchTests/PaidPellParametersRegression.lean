import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The seed/frame, body, runtime loop and final projection are all constructed
-- internally. The sole runtime word is the original Pell index.
example : ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
    ∀ k : ℕ, Runs M (natBits k) (natBits (PellGateParameters.denominator k))
      (coef * PaidPellParameters.sizeBudget H k) (coef * PaidPellParameters.sizeBudget H k) :=
  PaidPellParameters.raw_denominator

example : ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
    ∀ k : ℕ, Runs M (natBits k) (natBits (PellGateParameters.numerator k) ++
      natBits (PellGateParameters.denominator k))
      (coef * (PellRuntimeData.sizeBase H k) ^ 2)
      (coef * (PellRuntimeData.sizeBase H k) ^ 2) := PaidPellParameters.raw_pair

example : PellGateParameters.denominator 0 = 1 := rfl
example : PellGateParameters.denominator 1 = 2 := rfl
example : PellGateParameters.denominator 2 = 5 := rfl
example : PellGateParameters.denominator 3 = 12 := rfl
