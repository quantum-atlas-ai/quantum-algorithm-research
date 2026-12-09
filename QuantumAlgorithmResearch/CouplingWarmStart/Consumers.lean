import QuantumAlgorithmResearch.CouplingWarmStart.Main
import QuantumAlgorithmResearch.CouplingWarmStart.ClassicalCoupling
import QuantumAlgorithmResearch.CouplingWarmStart.GrandCoupling
import QuantumAlgorithmResearch.CouplingWarmStart.LocalKernel
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# End-to-end consumers of paid warm starts

Frozen supporting contract SW-END: initialize at a literal classical state,
run real stochastic kernels for r steps, load their output law, and apply m
real quantum channels. The reference classical kernel and quantum lift arise
from the same C. Marginals, diagonal absorption and classical stationarity
prove trace preservation; CP of the prescribed lift is the original legality
condition. Classical and quantum convergence are both derived from actual
powers of C. No assumed mixing or reference-output inequality remains.

The final error is sr + sm + r*etaP + m*etaT + etaLoad. Per-call access errors
are explicit physical assumptions; this abstract theorem is not a finite-gate
compiler or a proof of a graph-specific tail certificate.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

variable {N : ℕ}

/-- The classical model assumptions produce the source lift's invariant law. -/
theorem invariant_diagonal_of_coupling
    (π : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (hstat : P *ᵥ π = π) :
    ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) = if a = b then π a else 0 := by
  apply weighted_diagonal_stationarity_of_classical π P C
  · intro a
    exact congrFun hstat a
  · exact diagonal_coupling_of_absorbing_marginal P C hfst habs

/-- Ideal paid preparation: both stages use the same source coupling.
The initial state is really sampled and loaded, not granted as a warm oracle. -/
theorem ideal_paid_preheat_linear
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (hsnd : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (hstat : P *ᵥ π = π) (hCP : CompletelyPositive (couplingLift π C))
    (x : Fin N) (r m : ℕ) (sr sm : ℝ) (hsm : 0 ≤ sm)
    (hclassical : ∀ y : Fin N, survival C r x y ≤ sr)
    (hquantum : ∀ i j : Fin N, survival C m i j ≤ sm) :
    Matrix.traceNorm
      (couplingIterate π C m (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => P) (classicalPointMass x) r)) -
        qsampleMatrix π) / 2 ≤ sr + sm := by
  have hP := classical_column_stochastic_of_marginal P C hC hfst
  have hx := classicalPointMass_probability x
  have hp := classicalRun_probability (fun _ => P) (fun _ => hP)
    (classicalPointMass x) hx.1 hx.2 r
  have hc := classical_preheat_pointMass_tv_le_survival π (fun i => (hπ i).le) hπSum
    P C hC hfst hsnd hstat r x sr hclassical
  rw [← classicalRun_constant_eq_power] at hc
  have hw := paid_coupling_linear_bound π hπ hπSum C hC hCP
    (invariant_diagonal_of_coupling π P C hfst habs hstat)
    (classicalRun (fun _ => P) (classicalPointMass x) r) hp.1 hp.2 m sm hsm hquantum
  linarith

/-- Real classical and quantum implementations with independently charged errors.
The arbitrary loaded density rho may contain coherences; its trace-distance
loading error is preserved in the final bound rather than ignored. -/
theorem implemented_paid_preheat_linear
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hfst : ∀ a i j : Fin N, ∑ b : Fin N, C (a, b) (i, j) = P a i)
    (hsnd : ∀ b i j : Fin N, ∑ a : Fin N, C (a, b) (i, j) = P b j)
    (habs : ∀ (a b i : Fin N), a ≠ b → C (a, b) (i, i) = 0)
    (hstat : P *ᵥ π = π) (hCP : CompletelyPositive (couplingLift π C))
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (x : Fin N) (r m : ℕ) (sr sm ηP ηT ηload : ℝ) (hsm : 0 ≤ sm)
    (hclassical : ∀ y : Fin N, survival C r x y ≤ sr)
    (hquantum : ∀ i j : Fin N, survival C m i j ≤ sm)
    (hclassicalStep : ∀ j < r, ∀ y : Fin N,
      Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y) (fun i => P i y) ≤ ηP)
    (hquantumStep : ∀ j < m, ∀ X : Operator N, IsDensityOperator X →
      Matrix.traceNorm ((U j).map X - couplingLift π C X) / 2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun S (classicalPointMass x) r)) / 2 ≤ ηload) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun U m).map ρ - qsampleMatrix π) / 2 ≤
      sr + sm + (r : ℝ)*ηP + (m : ℝ)*ηT + ηload := by
  have hP := classical_column_stochastic_of_marginal P C hC hfst
  have hx := classicalPointMass_probability x
  have hp := classicalRun_probability S hS (classicalPointMass x) hx.1 hx.2 r
  have herr := classicalRun_error P hP S hS (classicalPointMass x) hx.1 hx.2 ηP r hclassicalStep
  have hmix := classical_preheat_pointMass_tv_le_survival π (fun i => (hπ i).le) hπSum
    P C hC hfst hsnd hstat r x sr hclassical
  have ht := classicalTV_triangle (classicalRun S (classicalPointMass x) r)
    (P^r *ᵥ classicalPointMass x) π
  have hw := paid_coupling_implemented_bound π hπ hπSum C hC hCP
    (invariant_diagonal_of_coupling π P C hfst habs hstat)
    (classicalRun S (classicalPointMass x) r) hp.1 hp.2 U ρ hρ m sm ηT ηload
    hsm hquantum hload hquantumStep
  linarith

/-- Shared-map consumer with CP, stochasticity, marginals and absorption
constructed from the real maps and probabilities, rather than assumed.
No efficient lookup or gate compiler is inferred from an arbitrary `F`. -/
theorem grand_paid_preheat_linear {R : Type*} [Fintype R]
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (w : R → ℝ) (F : R → Fin N → Fin N)
    (hw : ∀ k, 0 ≤ w k) (hwSum : ∑ k, w k = 1)
    (hstat : grandMarginal w F *ᵥ π = π)
    (x : Fin N) (r m : ℕ) (sr sm : ℝ) (hsm : 0 ≤ sm)
    (hclassical : ∀ y : Fin N, survival (grandKernel w F) r x y ≤ sr)
    (hquantum : ∀ i j : Fin N, survival (grandKernel w F) m i j ≤ sm) :
    Matrix.traceNorm
      (couplingIterate π (grandKernel w F) m
        (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => grandMarginal w F) (classicalPointMass x) r)) -
        qsampleMatrix π) / 2 ≤ sr + sm :=
  ideal_paid_preheat_linear π hπ hπSum (grandMarginal w F) (grandKernel w F)
    (grandKernel_column_stochastic w F hw hwSum)
    (grandKernel_first_marginal w F) (grandKernel_second_marginal w F)
    (grandKernel_diagonal_absorbing w F) hstat (grandKernel_lift_completelyPositive π w F hw)
    x r m sr sm hsm hclassical hquantum

end QuantumAlgorithmResearch.CouplingWarmStart
