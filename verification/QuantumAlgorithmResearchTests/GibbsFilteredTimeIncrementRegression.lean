import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingFilteredTimeIncrement
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict regression consumers for the actual filtered proposal time
increment chain (D08 continuation).

Every statement below is consumed exactly as proved in
`NoncommutingFilteredTimeIncrement`: the complete filtered proposal family
`Q p = physicalFilteredProposal H hH beta (localPauliMatrix n p)` of the
original local Pauli proposals of the same Gibbs state, the actual
`kmsCommutatorVector` of that same `hermGibbs`, and the actual proposal
measure `dllProposalMeasure beta` of variance `beta^2 / 4`. The increment
bound is consumed with its conservative explicit factor
`B = 2 * exp (beta^2 * kappa^2 / 8) / (1 - eta)`; no comparison, increment,
multiplier or rate premise is introduced here, no rate division occurs, and
the small-time factor is checked to vanish at `t = 0`. Nothing is claimed
about general D08 acceptance or any external gap statement. -/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsFilteredTimeIncrementRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The conservative explicit factor and its vanishing small-time shape -/

/-- Check 1a: the increment factor is literally the conservative signed
Gaussian moment expression `2 * exp (beta^2 kappa^2 / 8) / (1 - eta)`. -/
example (β K : ℝ) (k : ℕ) :
    noncommutingFilteredTimeIncrementFactor β K k =
      2 * Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 8) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k)) :=
  rfl

/-- Check 1b: the complete small-time factor vanishes at `t = 0`, so no
artificial factor larger than one survives at time zero. -/
example (β K : ℝ) (k : ℕ) :
    noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |(0 : ℝ)|) - 1) = 0 := by
  rw [abs_zero, mul_zero, Real.exp_zero, sub_self, mul_zero]

/-- Check 1c: the factor is nonnegative on the coercivity window `eta < 1`. -/
example (β K : ℝ) (k : ℕ)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1) :
    0 ≤ noncommutingFilteredTimeIncrementFactor β K k :=
  noncommutingFilteredTimeIncrementFactor_nonneg β K k heta

/-! ## 2. The complete local-Pauli filtered proposal time increment -/

/-- Check 2a: the exact increment bound of the actual filtered family
`U_t Q - Q`, with baseline zero and no supplied comparison premise. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
            (physicalFilteredProposal (pauliProductHamiltonian w J) hH β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
          physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      noncommutingFilteredTimeIncrementFactor β K k *
        (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_timeIncrement_le
    w J hH β K hK0 k hk1 hk hK hsmall heta Y t

/-- Check 2b: the derived complete filtered time bound, whose factor is
exactly `1` at `t = 0`. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      (1 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_time_le_timeIncrement
    w J hH β K hK0 k hk1 hk hK hsmall heta Y t

/-! ## 3. The pointwise full DLL energy increment -/

/-- Check 3a: the pointwise full DLL energy estimate on every complex
physical input, with the original `1 / (6 * n)` mass and `n > 0`. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        (2 + noncommutingFilteredTimeIncrementFactor β K k *
          (Real.exp (noncommutingPauliSharpRate β K k * |t|) - 1)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllTimePlainEnergy_abs_sub_le_timeIncrement
    hn w J hH β K hK0 k hk1 hk hK hsmall heta t X

/-! ## 4. The general vector/integral increment step -/

/-- Check 4a: the generic complete increment identity is the actual Gaussian
average of complete bare increments of the same unfiltered family. -/
example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A W : P → Operator D)
    (hW : ∀ p, W p = physicalRealTimeEvolution H hH t (A p) - A p) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t
            (physicalFilteredProposal H hH β (A p)) -
          physicalFilteredProposal H hH β (A p)) Y =
      ∫ s, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH s (W p)) Y ∂dllProposalMeasure β :=
  kmsCommutatorVector_filteredProposal_timeIncrement_integral H hH β t A W hW Y

end QuantumAlgorithmResearchTests.GibbsFilteredTimeIncrementRegression
