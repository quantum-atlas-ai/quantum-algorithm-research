/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

module

public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.TiSdpActualAlgorithmTran

public section

set_option autoImplicit false

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumAlgorithmResearch.OrderedSearchConstants.Round01

/-- A bounded-error SDP witness for ordered search on 60 inputs yields an explicit
translation-invariant prepared word with exactly three queries and success at least 19/20. -/
theorem tiSdp60_success95_actual_consumer
    (hsdp : tiSDPFeasible 60 3 (1 / 20 : ℝ)) :
    ∃ p : ℕ → (Fin 60 → ℂ),
      IsUnitaryCircuit (tiPolynomialQueryWord 60 3 p) ∧
      IsUnitaryCircuit (tiPolynomialPreparedWord 60 3 p) ∧
      QueryCount (tiPolynomialQueryWord 60 3 p) = 3 ∧
      GateCount (tiPolynomialQueryWord 60 3 p) = 3 ∧
      QueryCount (tiPolynomialPreparedWord 60 3 p) = 3 ∧
      GateCount (tiPolynomialPreparedWord 60 3 p) = 4 ∧
      ∀ j : Fin 120,
        1 - 1 / 20 ≤ Complex.normSq (Qatlib.Foundations.PureStateMath.Inner
          (tiPolynomialReadoutVector 60 3 (ospFun 60 j))
          (Run (Qatlib.Concepts.QueryWordCore.QueryMachinery.PhaseOracle (ospBit 60 j))
            (tiPolynomialPreparedWord 60 3 p) (Ket 0))) := by
  obtain ⟨p, _, _, _, hword, hprep, hq, hg, hpq, hpg, _, _, _, hchecks⟩ :=
    tiSdpActualAlgorithm 60 3 (1 / 20 : ℝ) hsdp
  refine ⟨p, hword, hprep, hq, hg, hpq, hpg, fun j => ?_⟩
  exact (hchecks.2 j).2.2.2.2.2.2

end QuantumAlgorithmResearch.OrderedSearchConstants.Round01
