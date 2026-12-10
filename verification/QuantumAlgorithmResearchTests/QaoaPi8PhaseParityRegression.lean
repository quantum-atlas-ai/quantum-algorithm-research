module

import QuantumAlgorithmResearch.QaoaClassicalSurrogates.Pi8PhaseParity
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open QaoaPi8

example : relativeExponent 4 2 % 4 = 2 := relative_exponent_mod_four 4 2 (by decide)
example : relativeExponent 5 2 % 8 = 4 := relative_exponent_odd 2 1
example : (1 + (1 : Int) * (-1)) * (1 + 1 * (-(-1))) = 0 :=
  opposite_parity_weight_zero 1 (-1) (Or.inl rfl) (Or.inr rfl)

run_cmd
  for decl in [``cut_mod_four, ``relative_exponent_mod_four, ``relative_exponent_odd,
      ``opposite_parity_weight_zero] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
