module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationDecomposition
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSpectrum
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliPopulation
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliDephasing
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap

@[expose] public section

/-! # Actual complete Pauli gaps bounded by the population minimum

The source-derived Z mass and exact population/coherence decomposition
bound the full gap below by min(delta_pop, 2 C). Together with the proved
population upper bound 4 C, this gives delta_pop/2 <= delta_0. The earlier
Schur comparison and population compression bound finish the two-sided
chain. If delta_pop <= 2 C, both complete gaps equal delta_pop.

The extra inequality in the last theorem is explicit. This module does
not claim the unrestricted exact equality, which requires the sharper
single-mismatch coherence comparison.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The actual Z proposals give an unconditional complete-space lower
bound, with all source frequencies and complex coordinates retained. -/
theorem fullDiagonalPauli_min_populationGap_le_plainGap (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    min (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  fullSourcePlainGap_monomial_lower_of_coherence (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn)
    lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC)
    (fullPauliXYZ_plain_coherence_lowerBound lam hβ)

/-- The actual population gap controls the complete plain gap within a
factor two, uniformly in the register size and the diagonal energy table. -/
theorem fullDiagonalPauli_half_populationGap_le_plainGap (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have hp := fullDiagonalPauli_populationGap_pos n hn lam hβ
  have hu := fullDiagonalPauli_populationGap_le_fourC hn lam β
  apply le_trans _ (fullDiagonalPauli_min_populationGap_le_plainGap hn lam hβ)
  apply le_min
  · linarith
  · linarith

/-- All three true minima, with the physical normalization unchanged. -/
theorem fullDiagonalPauli_population_gap_chain (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC :=
  ⟨fullDiagonalPauli_populationGap_pos n hn lam hβ,
    fullDiagonalPauli_half_populationGap_le_plainGap hn lam hβ,
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceGap_lower (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n),
    fullSourceDampedGap_le_population (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n),
    fullDiagonalPauli_populationGap_le_fourC hn lam β⟩

/-- When the population minimum is at most the already proved Z mass,
it is the actual minimum of both complete parents. -/
theorem fullDiagonalPauli_gaps_eq_population_of_le_twoC (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (hpop : fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
        fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have hl := fullDiagonalPauli_min_populationGap_le_plainGap hn lam hβ
  rw [min_eq_left hpop] at hl
  have hchain := fullDiagonalPauli_population_gap_chain hn lam hβ
  constructor
  · exact le_antisymm (hchain.2.2.1.trans hchain.2.2.2.1) hl
  · exact le_antisymm hchain.2.2.2.1 (hl.trans hchain.2.2.1)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
