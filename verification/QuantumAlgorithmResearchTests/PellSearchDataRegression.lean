import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Four original canonical natural fields, in threshold/index/pair order.
example (x : PellSearchData.State) : PellSearchData.encode x =
    natBits x.threshold ++ (natBits x.index ++ (natBits x.first ++ natBits x.second)) := rfl

example (T n k : ℕ) :
    (PellSearchData.step^[n]) (PellSearchData.stateAt T k) =
      PellSearchData.stateAt T (PellGateParameters.search T n k) :=
  PellSearchData.iterate_stateAt T n k

-- The original firstIndex has fuel exactly T, without a max wrapper.
example (T : ℕ) : (PellSearchData.step^[T]) (PellSearchData.seed T) =
    ⟨T, PellGateParameters.search T T 0,
      PellGateParameters.numerator (PellGateParameters.firstIndex T),
      PellGateParameters.denominator (PellGateParameters.firstIndex T)⟩ :=
  PellSearchData.iterate_seed T

example (x : PellSearchData.State) (h : x.threshold ≤ x.second) :
    PellSearchData.step x = x := PellSearchData.step_of_crossed x h
example (x : PellSearchData.State) (h : x.second < x.threshold) :
    PellSearchData.step x =
      ⟨x.threshold, x.index + 1, x.first + 2 * x.second, x.first + x.second⟩ :=
  PellSearchData.step_of_lt x h

-- Saturation is observable even when the iteration fuel exceeds the crossing.
example : (PellSearchData.step^[4]) (PellSearchData.seed 2) = ⟨2, 1, 3, 2⟩ := rfl
example : (PellSearchData.step^[5]) (PellSearchData.seed 0) = ⟨0, 0, 1, 1⟩ := rfl
example : ((PellSearchData.step^[0]) (PellSearchData.seed 0)).index = 0 := rfl
example : (PellSearchData.step^[3]) (PellSearchData.seed 3) = ⟨3, 2, 7, 5⟩ := rfl

example {n T : ℕ} (hn : n ≤ T) :
    (PellSearchData.encode ((PellSearchData.step^[n]) (PellSearchData.seed T))).length ≤ 12 * T + 8 :=
  PellSearchData.trajectory_length_bound hn
example (T : ℕ) :
    (natBits T ++ framed (PellSearchData.encode (PellSearchData.seed T))).length ≤ 8 * T + 26 :=
  PellSearchData.input_length_bound T
example (H T : ℕ) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PellSearchData.encode PellSearchData.step
    (fun x => H * (1 + (PellSearchData.encode x).length) ^ 4) T (PellSearchData.seed T) ≤
      let W := 12 * T + 8
      1 + (8 * T + 26) + T + W + T * (H * (1 + W) ^ 4) + T * W :=
  PellSearchData.budgetBase_bound H T
example (H T : ℕ) :
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PellSearchData.encode PellSearchData.step
      (fun x => H * (1 + (PellSearchData.encode x).length) ^ 4) T (PellSearchData.seed T)) ^ 2 ≤
      (1000000 * (H + 1)) ^ 2 * (1 + T) ^ 10 := PellSearchData.squared_budget_bound H T
example (T : ℕ) (hT : 0 < T) :
    T ≤ ((PellSearchData.step^[T]) (PellSearchData.seed T)).second ∧
      ((PellSearchData.step^[T]) (PellSearchData.seed T)).second < 3 * T :=
  PellSearchData.final_size T hT
