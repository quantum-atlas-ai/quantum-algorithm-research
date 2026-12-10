module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanComplexGap

/-! Strict consumers for the published integer bridge. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification

-- The strict consumer fixes the signatures on denominator-cleared inputs.
example (b x y : Int) :
    edgeEnergy (-b) x y - edgeEnergy b x y = 4 * (b * x) :=
  marked_edge_delta b x y

example {x y unit rayleigh energy : Int}
    (hx : 0 ≤ x) (hp : rayleigh ≤ unit)
    (hkeep : unit * unit + x * x + y * y - 2 * (x * rayleigh) ≤ energy) :
    (unit - x) * (unit - x) + y * y ≤ energy :=
  keep_frequency hx hp hkeep

example {energy offset coefficient unit off : Int}
    (henergy : offset + coefficient * off ≤ energy)
    (hoffset : 0 ≤ offset) (hoff : 0 ≤ off) (hcoefficient : unit ≤ 2 * coefficient)
    (hunit : 0 ≤ unit) :
    offset ≤ energy ∧ unit * off ≤ 2 * energy :=
  keep_direction henergy hoffset hoff hcoefficient hunit

-- A nonzero imaginary component cancels in the difference of edge energies.
example : edgeEnergy (-3) 2 7 - edgeEnergy 3 2 7 = 24 :=
  marked_edge_delta 3 2 7

example : (4 - (2 : Int)) * (4 - 2) + 1 * 1 ≤ 9 :=
  keep_frequency (x := 2) (rayleigh := 3) (by decide) (by decide) (by decide)
