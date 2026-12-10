module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GluedReadout
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.ResistanceParity
import Lean.Util.CollectAxioms

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped BigOperators

-- Both nonzero interior loads reach the same scalar terminal.
example (x₁ x₂ y : ℝ) (h₁ : x₁ + y = 2) (h₂ : x₂ + y = 2 * 2)
    (ht : (1 / 2 : ℝ) * (x₁ + y + (x₂ + y)) + y = 5) : y = 2 := by
  let A := LinearEquiv.refl ℝ ℝ
  let B := LinearMap.id (R := ℝ) (M := ℝ)
  have ht' : (1 / 2 : ℝ) • (B x₁ + B y + (B x₂ + B y)) + B y = 5 := by
    simpa [B, smul_eq_mul] using ht
  have res := GluedReadout.terminal_equation A B B B A B B B B 1 x₁ 2 x₂ 5 y
    (by simpa [A, B, smul_eq_mul] using h₁)
    (by simpa [A, B, smul_eq_mul] using h₂) ht'
  norm_num [A, B, GluedReadout.schurApply, GluedReadout.projectedInterior] at res
  exact res

-- Reject a zero-query budget for a two-bit acceptance representation with the certified gaps.
example {U : Type} (terms : Finset U) (support : U → Finset (Fin 2))
    (f : U → (Fin 2 → Bool) → ℝ) (R : (Fin 2 → Bool) → ℝ)
    (hlocal : ∀ u ∈ terms, ∀ x y, (∀ j ∈ support u, x j = y j) → f u x = f u y)
    (hcard : ∀ u ∈ terms, (support u).card ≤ 0)
    (hgap : ∀ x, ((∏ i, if x i then (-1 : ℝ) else 1) = 1 ∧ R x ≤ 1 / 8) ∨
      ((∏ i, if x i then (-1 : ℝ) else 1) = -1 ∧ 1 ≤ R x))
    (haccept : ∀ x,
      (R x ≤ 1 / 8 → 0 < ∑ u ∈ terms, f u x) ∧
      (1 ≤ R x → (∑ u ∈ terms, f u x) < 0)) : False := by
  have lower := ResistanceParity.resistance_query_degree_bound terms support f R 1 1 0 hlocal
    (by simpa using hcard) (by norm_num) hgap haccept
  norm_num at lower

run_cmd
  for decl in [``GluedReadout.terminal_equation, ``GluedReadout.projection_error,
      ``GluedReadout.terminal_norm_square, ``ResistanceParity.track_preserved,
      ``ResistanceParity.crossing_spokes, ``ResistanceParity.threshold_gap,
      ``ResistanceParity.resistance_query_degree_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
