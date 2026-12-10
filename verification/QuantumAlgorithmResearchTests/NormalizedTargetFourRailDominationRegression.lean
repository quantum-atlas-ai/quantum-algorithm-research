module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetFourRailDomination
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

run_cmd do
  for n in [``four_rail_original_phase_choi_domination, ``four_rail_intermittent_cptni,
      ``four_rail_intermittent_reference_precision, ``four_rail_prepared_reference_precision] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses {a}"
