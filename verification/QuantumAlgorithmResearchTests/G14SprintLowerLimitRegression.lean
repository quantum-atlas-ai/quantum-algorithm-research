module

import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerLimit

/-! # Strict consumers for ordinary queries at finite machine horizons -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.G14SprintLowerLimitRegression

open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

private def controller (pc : ℕ) : PrepMachineStep 2 1 :=
  match pc with
  | 0 => .query false 1
  | 1 => .query true 2
  | _ => .halt true

/-- Two steps execute the ordinary forward and inverse calls but stop before acceptance. -/
example :
    (machinePrefix controller 2 0).1 = .query false (.query true .halt) ∧
      (machinePrefix controller 2 0).2 () = false := ⟨rfl, rfl⟩

/-- One further classical step records the actual accepting result at the same query cost. -/
example :
    (machinePrefix controller 3 0).2 () = true ∧
      (pathCharge (machinePrefix controller 3 0).1 ()).1 = 2 :=
  ⟨rfl, rfl⟩

end QuantumAlgorithmResearchTests.G14SprintLowerLimitRegression
