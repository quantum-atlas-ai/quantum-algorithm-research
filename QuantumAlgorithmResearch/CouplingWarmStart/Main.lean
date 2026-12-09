import QuantumAlgorithmResearch.CouplingWarmStart.Kernel
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.PureTargetEntrywiseBound
import QuantumAlgorithmResearch.CouplingWarmStart.Classical
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The same coupling, a real warm input, and linear trace error

The stationary-diagonal theorem consumes the actual power of the prescribed
coupling lift. Reality, positivity, and its entrywise survival representation
are proved in `Kernel`, not assumed as an output contract. `Spectral` then
removes the square root in the usual fidelity-to-trace estimate.

Frozen auxiliary contract SW-LINEAR: for every positive normalized pi, a
column-stochastic C whose prescribed lift is CP and whose diagonal weighted
law is invariant, every nonnegative bound s on all actual m-step survival
probabilities bounds the half trace distance of T_C^m(diag pi) by s.
The invariant law is a classical finite-sum condition, and is derived from the
ordinary marginals, diagonal absorption, and P pi = pi for legal couplings.
The paid theorem has no assumed reference-state convergence inequality.
-/

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

variable {N : ℕ}

/-- Repeated physical calls coincide with the algebraic power of the source lift. -/
theorem repeated_couplingChannel_eq (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (m : ℕ) (A : Operator N) :
    (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.repeatedChannel (couplingChannel π hπ C hCP hstat) m).map A =
      couplingIterate π C m A := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.repeatedChannel_succ, couplingIterate_succ, ih]; rfl

/-- Linear trace error for the stationary classical mixture. This is not a
bound on arbitrary coherent input states having the same diagonal. -/
theorem stationary_diagonal_linear_trace_bound
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m (stationaryDiagonal π) - qsampleMatrix π) / 2 ≤ s := by
  have hσ := couplingIterate_preservesDensity π hπ C hCP hstat m
    (stationaryDiagonal π) (stationaryDiagonal_density π (fun i => (hπ i).le) hπSum)
  have hreal := target_sub_iterate_im π hπ C hC m
  have hnonneg := target_sub_iterate_re_nonneg π hπ C hC m
  have hbound := target_sub_iterate_entrywise_bound π hπ C hC m s hsurvival
  rw [qsampleMatrix_eq_outerProduct] at hreal hnonneg hbound
  have h := Qatlib.Concepts.MixedFidelity.FidelityMetric.PureTargetEntrywiseBound.halfTraceDistance_outerProduct_sub_le_of_entrywise (stationaryAmplitude π)
    (couplingIterate π C m (stationaryDiagonal π)) s
    (stationaryAmplitude_normalized π (fun i => (hπ i).le) hπSum)
    hσ.1 hσ.2 hs hreal hnonneg hbound
  rw [← qsampleMatrix_eq_outerProduct] at h
  have he : couplingIterate π C m (stationaryDiagonal π) - qsampleMatrix π =
      -(qsampleMatrix π - couplingIterate π C m (stationaryDiagonal π)) := by abel
  rw [he, Matrix.traceNorm_neg]
  exact h

/-- Load an actual probability law, then call the same source channel. The
reference-state convergence premise of `paid_warm_transfer` is discharged. -/
theorem paid_coupling_linear_bound
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (m : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p) - qsampleMatrix π) / 2 ≤
      Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p π + s := by
  have href := stationary_diagonal_linear_trace_bound π hπ hπSum C hC hCP hstat m s hs hsurvival
  have hw := Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.paid_warm_transfer (couplingChannel π hπ C hCP hstat) p π m
    (qsampleMatrix π) s hp hpSum (fun i => (hπ i).le) hπSum
  simp only [repeated_couplingChannel_eq] at hw
  exact hw href

/-- The implementation version retains each physical channel and actual loaded
state. Only per-call implementation errors, not a reference mixing theorem,
remain as physical access assumptions. -/
theorem paid_coupling_implemented_bound
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (C : CouplingMatrix N) (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : ∑ i, p i = 1)
    (S : ℕ → QuantumChannel N N) (ρ : Operator N) (hρ : IsDensityOperator ρ)
    (m : ℕ) (s η ηload : ℝ) (hs : 0 ≤ s)
    (hsurvival : ∀ i j : Fin N, survival C m i j ≤ s)
    (hload : Matrix.traceNorm (ρ - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p) / 2 ≤ ηload)
    (hstep : ∀ j < m, ∀ X : Operator N, IsDensityOperator X →
      Matrix.traceNorm ((S j).map X - couplingLift π C X) / 2 ≤ η) :
    Matrix.traceNorm ((Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.implementedRun S m).map ρ - qsampleMatrix π) / 2 ≤
      Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p π + s + ηload + (m : ℝ) * η := by
  have href := stationary_diagonal_linear_trace_bound π hπ hπSum C hC hCP hstat m s hs hsurvival
  apply Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.paid_warm_implemented (couplingChannel π hπ C hCP hstat) S p π m
    (qsampleMatrix π) ρ s η ηload hp hpSum (fun i => (hπ i).le) hπSum hρ hload hstep
  simp only [repeated_couplingChannel_eq]
  exact href

end QuantumAlgorithmResearch.CouplingWarmStart
