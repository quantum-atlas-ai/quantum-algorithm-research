module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedResistance
import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the grounded solve and the two-reference readout. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GluedReadout
open scoped InnerProductSpace

/-- Retain the active update in the Schur solve while evaluating the original demand energy. -/
example {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : X ≃ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D W : Y →ₗ[ℝ] Y)
    (S : Y ≃ₗ[ℝ] Y) (hS : ∀ y, S y = D y - C (A.symm (B y)) + W y)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ)
    (b : X) (q : Y) :
    let p := q - C (A.symm b)
    let y := S.symm p
    let x := A.symm (b - B y)
    ⟪b, x⟫_ℝ + ⟪q, y⟫_ℝ = ⟪b, A.symm b⟫_ℝ + ⟪p, S.symm p⟫_ℝ := by
  have h := grounded_block_solution A B C D W S hS b q
  exact grounded_resistance_split A B C D W S hS hA hBC b _ q _ h.1 h.2

/-- With the working precision split, the combined readout has relative error at most 3ε/16. -/
example {E : Type*} [SeminormedAddCommGroup E]
    (p approx : E) {h hApprox terminalApprox output R ε : ℝ}
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hSplit : R = h + ‖p‖ ^ 2) (hDirichlet : 0 ≤ h)
    (hProjection : ‖approx - p‖ ≤ ε / 32 * Real.sqrt R)
    (hShorted : |hApprox - h| ≤ ε / 64 * R)
    (hTerminal : |terminalApprox - ‖approx‖ ^ 2| ≤ 4 * (ε / 64) * R)
    (hNumerical : |output - (hApprox + terminalApprox)| ≤ ε / 64 * R) :
    |output - R| ≤ 3 * ε / 16 * R := by
  have h := grounded_readout_accuracy p approx hR (by positivity : 0 ≤ ε / 32)
    (by linarith) hSplit hDirichlet hProjection hShorted hTerminal hNumerical
  convert h using 1
  ring

run_cmd
  for decl in [``grounded_block_solution, ``grounded_resistance_split, ``harmonic_projection_defect,
      ``orthogonal_cross_bound, ``projected_resistance_error, ``grounded_harmonic_cross,
      ``grounded_projection_error,
      ``common_representative_stretch, ``common_shift_of_axis_counts,
      ``two_reference_projection_error, ``grounded_readout_accuracy] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
