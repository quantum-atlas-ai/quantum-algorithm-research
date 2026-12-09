import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellFirstIndex
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One actual machine precedes every original threshold. Neither a seed,
-- comparison result, crossing index nor intermediate run is supplied.
example : ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0<H ∧ 0<coef ∧
    ∀ T : ℕ, Runs M (natBits T) (natBits (PellGateParameters.search T T 0))
      (coef*PaidPellFirstIndex.sizeBudget H T) (coef*PaidPellFirstIndex.sizeBudget H T) :=
  PaidPellFirstIndex.raw_firstIndex

-- The polynomial is in numerical T, not the bit length of T.
example : ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0<coef ∧
    ∀ T : ℕ, Runs M (natBits T) (natBits (PellGateParameters.firstIndex T))
      (coef*(1+T)^10) (coef*(1+T)^10) := PaidPellFirstIndex.raw_firstIndex_polynomial

example : ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q+1))), 0<H ∧ 0<coef ∧
    ∀ T : ℕ, Runs M (natBits T)
      (natBits T ++ (natBits (PellGateParameters.firstIndex T) ++
        (natBits (PellGateParameters.numerator (PellGateParameters.firstIndex T)) ++
          natBits (PellGateParameters.denominator (PellGateParameters.firstIndex T)))))
      (coef*PaidPellFirstIndex.stateBudget H T) (coef*PaidPellFirstIndex.stateBudget H T) :=
  PaidPellFirstIndex.raw_state

-- Original zero/one thresholds need no max wrapper; equality already stops.
example : PellGateParameters.firstIndex 0 = 0 := rfl
example : PellGateParameters.firstIndex 1 = 0 := rfl
example : PellGateParameters.firstIndex 2 = 1 := rfl
example : PellGateParameters.firstIndex 5 = 2 := rfl
example (n : ℕ) : PellGateParameters.search 2 (n+1) 1 = 1 := rfl
example : (PellSearchData.step^[5]) (PellSearchData.seed 1) = ⟨1,0,1,1⟩ := rfl
example (x : PellSearchData.State) (h : x.threshold = x.second) :
    PellSearchData.step x = x := PellSearchData.step_of_crossed x h.le
