module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ResistanceRound3
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the cut bound and the parity trace-moment steps. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.Round3

/-- Oriented flow on the unit-conductance spokes has unit net flux across the cut. -/
example (spokes : List Rat) (hFlux : spokes.sum = 1) :
    1 ≤ (spokes.length : Rat) * squareSum spokes :=
  unit_cut_energy spokes hFlux

/-- The two assignments of a missing bit occur with opposite signed coefficients. -/
example (coefficients : List Rat) :
    (coefficients.flatMap fun coefficient => [coefficient, -coefficient]).sum = 0 :=
  cancellation coefficients

/-- A trace-moment ratio of two per moment forces at least one memory bit per moment. -/
example (moments memory base : Nat) (hBase : 0 < base)
    (hMoment : (2 * base) ^ moments ≤ 2 ^ memory * base ^ moments) :
    moments ≤ memory :=
  trace_moment_memory moments memory base hBase hMoment

run_cmd
  for decl in [``unit_cut_energy, ``cancellation, ``trace_moment_memory] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
