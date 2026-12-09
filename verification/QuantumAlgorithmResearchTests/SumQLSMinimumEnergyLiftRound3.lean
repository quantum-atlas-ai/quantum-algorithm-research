module

import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSRound3
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the pinned-history and precision bounds. -/

set_option autoImplicit false
set_option warningAsError true

open SumQLSRound3

/-- The endpoint of a pinned walk is its pin plus the signed increments. -/
example (pin : Rat) (increments : List Rat) :
    (pin + increments.sum) * (pin + increments.sum) ≤
      ((increments.length + 1 : Nat) : Rat) * (pin * pin + squareSum increments) :=
  pinned_point pin increments

/-- A common path energy bounds the total squared amplitudes at the endpoints. -/
example (paths : List (List Rat)) (pin energy : Rat) (vertices : Nat)
    (hEnergy : 0 ≤ energy) (hCount : paths.length ≤ vertices)
    (hPaths : ∀ inc ∈ paths,
      inc.length + 1 ≤ vertices ∧ pin * pin + squareSum inc ≤ energy) :
    squareSum (paths.map fun inc => pin + inc.sum) ≤
      (vertices : Rat) * ((vertices : Rat) * energy) :=
  pinned_coercivity paths pin energy vertices hEnergy hCount hPaths

/-- Here `t` is the fourth root of the low spectral scale. -/
example (t η : Rat) (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hη : 0 ≤ η) (hScale : 128 * η ≤ t) :
    64 * η * (t * t + η) ≤ t * t :=
  separating_precision t η ht ht₁ hη hScale

/-- Above the masking scale the common high-mode state meets the squared bound. -/
example (t η : Rat) (ht : 0 ≤ t) (hScale : 2 * t ≤ η) :
    2 * t * t ≤ η * η :=
  masking_precision t η ht hScale

run_cmd
  for decl in [``pinned_point, ``pinned_coercivity, ``separating_precision,
      ``masking_precision] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
