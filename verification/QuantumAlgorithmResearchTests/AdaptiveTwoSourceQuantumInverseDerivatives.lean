module

import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.QueryDerivatives
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.RecordSelection
import QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse.PurifiedExtrapolation
import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers of the purified density, coherence and interpolation bounds. -/

set_option autoImplicit false
set_option warningAsError true

open QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
open scoped BigOperators

/-- The trace norm bounds the exact entrywise derivative of the circuit density. -/
example (ψ : EuclideanSpace ℂ (Fin 3)) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Fin 3)))) (k : ℕ) (θ : ℝ) :
    Matrix.traceNorm (fun i j => iteratedDeriv k (fun t =>
      ((purifiedState ψ t slots) i) * star ((purifiedState ψ t slots) j)) θ) ≤
      (2 * (slots.length : ℝ)) ^ k :=
  purifiedDensity_derivative_bound ψ hψ slots k θ

/-- With a hidden bit, the output witness exchanges the two signal modes and leaves
the hidden bit unchanged. -/
example (ψ : EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin 2))) (hψ : ‖ψ‖ ≤ 1)
    (slots : List (QuerySlot (EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin 2)))))
    (k : ℕ) (θ : ℝ) :
    (∑ y : Fin 3, |∑ j : Fin 2 × Fin 2,
      (iteratedDeriv k (fun t => (purifiedState ψ t slots) (y, j) *
        star ((purifiedState ψ t slots) (y, (j.1, Equiv.swap 0 1 j.2)))) θ).re|) ≤
      (2 * (slots.length : ℝ)) ^ k :=
  purifiedRecord_coefficient_bound
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1)) ψ hψ slots k θ

/-- Any selection of n+1 sorted nodes from the regular grid yields bounded extrapolation
of a degree-n polynomial to the rough endpoint. -/
example (n : ℕ) (hn : 0 < n) (nodes : Fin (n + 1) ↪o Fin (12 * (n + 1)))
    (R endpoint U : ℝ) (hR : 0 ≤ R) (he : |endpoint| ≤ R) (hU : 0 ≤ U)
    (P : Polynomial ℝ) (hP : P.degree < (n + 1 : ℕ))
    (hValues : ∀ j, |P.eval (-1 + 2 / ((12 * (n + 1) - 1 : ℕ) : ℝ) * (nodes j).val)| ≤ U) :
    |P.eval endpoint| ≤ (24 * Real.exp 1 * (R + 1)) ^ n * U :=
  grid_polynomial_eval_bound n hn nodes R endpoint U hR he hU P hP hValues

/-- An endpoint signal larger than the extrapolation error at unit scaled budget
forces a strictly larger actual scaled budget. -/
example (Q n : ℕ) (h R α β W : ℝ) (hh : 0 < h) (hR : 0 ≤ R)
    (hFinite : β / 12 ≤ (24 * Real.exp 1 * (R + 1)) ^ n * α * W +
      ((24 * Real.exp 1 * (R + 1)) ^ n + 1) * (((12 * (n + 1) + 1 : ℝ) *
        ((2 * (Q : ℝ) * (h * (R + 1))) ^ (n + 1) / n.factorial))))
    (hGap : (24 * Real.exp 1 * (R + 1)) ^ n * α * W +
      ((24 * Real.exp 1 * (R + 1)) ^ n + 1) * ((12 * (n + 1) + 1 : ℝ) / n.factorial) <
        β / 12) :
    1 / (2 * h * (R + 1)) < (Q : ℝ) :=
  hard_budget_of_extrapolation Q n hh hR hFinite hGap

/-- A three-record protocol with one discarded bit and a two-mode output obeys the
inverse-noise hard bound when its record envelopes and accuracy events satisfy the contract. -/
example (C W : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ (ψ : EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin 2)))
        (slots : List (QuerySlot (EuclideanSpace ℂ (Fin 3 × (Fin 2 × Fin 2))))),
      ‖ψ‖ ≤ 1 →
      let h := ρ ^ 3 / (1 / 4)
      let m := recordFunction (Equiv.refl (Fin 2 × Fin 2)) (fun t => purifiedState ψ t slots)
      let f := recordFunction (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1))
        (fun t => purifiedState ψ t slots)
      (∀ y, 0 ≤ m y (h * 2)) →
      (∑ y, m y (h * 2)) ≤ 1 →
      (∃ rough : Finset (Fin 3), (2 / 3 ≤ ∑ y ∈ rough, m y (h * 2)) ∧
        ∀ y ∈ rough, ρ * m y (h * 2) ≤ f y (h * 2)) →
      (∀ n : ℕ, 0 < n →
        ∃ (smooth : Fin (12 * (n + 1)) → Finset (Fin 3)) (window : Fin 3 → ℝ),
          (∀ y, 0 ≤ window y) ∧ (∑ y, window y) ≤ W ∧
            (∀ i, 2 / 3 ≤ ∑ y ∈ smooth i, m y (h * interpolationGrid n i)) ∧
            (∀ i, ∀ y ∈ smooth i, |f y (h * interpolationGrid n i)| ≤ C * ρ ^ 2 * window y)) →
      (1 / 4) / (48 * (2 + 1) * ρ ^ 3) < (slots.length : ℝ) :=
  purified_hard_budget_small_noise
    (Equiv.prodCongr (Equiv.refl (Fin 2)) (Equiv.swap (0 : Fin 2) 1))
    2 2 (1 / 4) C W (by norm_num) (by norm_num) le_rfl (by norm_num) hC hW

run_cmd
  for decl in [``purifiedState_derivative_bound, ``stateDensity_derivative,
      ``purifiedDensity_derivative_bound, ``purifiedRecord_coefficient_bound,
      ``purifiedRecord_derivative_bound, ``no_overflow_of_open_interval,
      ``grid_interpolation_weights, ``grid_polynomial_eval_bound,
      ``enough_records_for_interpolation, ``endpoint_pair_query_lower,
      ``endpoint_extrapolation_necessary, ``purified_grid_taylor_bound,
      ``purifiedRecord_lipschitz, ``purified_endpoint_budget, ``hard_budget_of_extrapolation,
      ``purified_hard_budget, ``exists_extrapolation_degree, ``purified_hard_budget_small_noise] do
    for axiomName in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
