module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanTransparentRound3
public meta import Lean.Elab.Command
import Lean.Elab.Tactic.Omega
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the Round 3 certificates. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification

-- A clause with one satisfied literal makes the violation polynomial vanish.
example : falseProduct [false, true] = 1 - bit ([false, true].any id) :=
  clause_polynomial [false, true]

example : bit false = bit true * bit false ↔ false = (true && false) :=
  and_equation true false false

example : bit true = 1 - bit false ↔ true = !false :=
  not_equation false true

example : (∀ row ∈ [[false, true], [true]], falseProduct row = 0) ↔
    (∀ row ∈ [[false, true], [true]], row.any id = true) :=
  cnf_equations _

-- Three rows represent the retained, unmarked, and marked weights of one edge.
-- A rare marked weight is retained separately, even when the signed difference is large.
example : 4 * (5 * 2 + 4 * 2 + 1 * 10 : Int) ≤ 5 * (5 * 2 + 4 * 2 + 1 * 10) ∧
    5 * (5 * 2 + 4 * 2 + 1 * 10 : Int) ≤ 6 * (5 * 2 + 4 * 2 + 1 * 10) := by
  exact count_sandwich [(5, 5, 2), (4, 4, 2), (1, 1, 10)] (by simp)

-- Feed the same energy envelopes to the low/high discriminator.
example (t lowApprox highApprox : Int) (ht : 0 < t)
    (low high : List (Int × Int × Int))
    (hrow : ∀ rows ∈ [low, high], ∀ row ∈ rows,
      0 ≤ row.2.2 ∧ 4 * row.1 ≤ 5 * row.2.1 ∧ 5 * row.2.1 ≤ 6 * row.1)
    (hle : (low.map fun row => row.1 * row.2.2).sum ≤ t)
    (hge : 4 * t ≤ (high.map fun row => row.1 * row.2.2).sum)
    (hl : (low.map fun row => row.2.1 * row.2.2).sum = lowApprox)
    (hh : (high.map fun row => row.2.1 * row.2.2).sum = highApprox) :
    lowApprox < 2 * t ∧ 2 * t < highApprox := by
  have hlo := (count_sandwich low (hrow low (by simp))).2
  have hhi := (count_sandwich high (hrow high (by simp))).1
  rw [hl] at hlo
  rw [hh] at hhi
  exact threshold_separation t lowApprox highApprox ht (by omega) (by omega)

run_cmd do
  for target in #[
      ``clause_polynomial,
      ``and_equation,
      ``not_equation,
      ``cnf_equations,
      ``count_sandwich,
      ``threshold_separation] do
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
    Lean.logInfo m!"{target} depends on {axioms}"
