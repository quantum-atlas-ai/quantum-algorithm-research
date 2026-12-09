import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

example (k : ℕ) : (PellRuntimeData.step^[k]) (1, 1) = PellGateParameters.pair k :=
  PellRuntimeData.iterate_eq_pair k
example (k : ℕ) : (PellRuntimeData.encode (PellGateParameters.pair k)).length ≤ 8 * k + 6 :=
  PellRuntimeData.encode_pair_length k
example {j k : ℕ} (hj : j ≤ k) :
    (PellRuntimeData.encode ((PellRuntimeData.step^[j]) (1, 1))).length ≤ 8 * k + 6 :=
  PellRuntimeData.trajectory_length_bound hj
example (H k : ℕ) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PellRuntimeData.encode PellRuntimeData.step
    (fun x => H * (1 + (PellRuntimeData.encode x).length) ^ 4) k (1, 1) ≤
    let W := 8 * k + 6
    1 + (2 * k + 14) + k + W + k * (H * (1 + W) ^ 4) + k * W :=
  PellRuntimeData.budgetBase_bound H k
example : PellRuntimeData.step (1, 1) = (3, 2) := rfl
example : PellRuntimeData.step (3, 2) = (7, 5) := rfl
example : (framed (PellRuntimeData.encode (1, 1))).length = 13 := rfl
