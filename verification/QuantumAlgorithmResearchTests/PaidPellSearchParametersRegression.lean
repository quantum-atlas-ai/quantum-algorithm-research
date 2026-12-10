import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchParameters
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Sole threshold -> exact original first-crossing denominator and certified
-- precision. The same fixed machine handles all thresholds, including zero.
example : ∃ (q H c coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))),
    0<H ∧ 0<c ∧ 0<coef ∧ ∀ T : ℕ,
      Runs M (natBits T)
        (natBits (PellGateParameters.denominator (PellGateParameters.firstIndex T)) ++
          natBits (Nat.clog 2 (18000 * (PellGateParameters.denominator (PellGateParameters.firstIndex T))^2)))
        (coef*PaidPellSearchParameters.sizeBudget H c T)
        (coef*PaidPellSearchParameters.sizeBudget H c T) :=
  PaidPellSearchParameters.raw_parameters

example (T : ℕ) (hT : 0<T) :
    T ≤ PellGateParameters.denominator (PellGateParameters.firstIndex T) ∧
      PellGateParameters.denominator (PellGateParameters.firstIndex T) < 3*T :=
  PaidPellSearchParameters.selected_denominator_bounds T hT

-- The linear crossing bound requires T>0; at zero the actual denominator is 1.
example : PellGateParameters.denominator (PellGateParameters.firstIndex 0) = 1 := rfl
example : PellGateParameters.denominator (PellGateParameters.firstIndex 1) = 1 := rfl
example : PellGridTable.tablePrecision (PellGateParameters.firstIndex 0) = 15 := by decide
example : PellGridTable.tablePrecision (PellGateParameters.firstIndex 1) = 15 := by decide
example : PellGateParameters.denominator (PellGateParameters.firstIndex 2) = 2 := rfl
example : PellGateParameters.search 2 1 1 = 1 := rfl
