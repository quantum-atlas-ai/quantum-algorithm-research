import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationActualKernel
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly


/-! Strict consumers of the complete physical population--coherence block.
The goals use the literal complete-parent difference and six coordinates.
No comparison entry identity, positivity, kernel statement, or injectivity
of the Bohr-frequency map is accepted as a hypothesis.
-/

set_option warningAsError true

open Matrix QuantumAlgorithm
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder

/-- Beta is arbitrary; the hypotheses concern only the actual basis region. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)).PosSemidef := by
  exact tfim2PopulationDifferenceBlock_posSemidef J h β hJ hh

/-- Every complex direction is retained, including independent `E03,E30` components. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (z : Fin 6 → ℂ) :
    0 ≤ star z ⬝ᵥ
      ((((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
        (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
        (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)) *ᵥ z) := by
  exact (tfim2PopulationDifferenceBlock_posSemidef J h β hJ hh).dotProduct_mulVec_nonneg z

private theorem population_literal_gibbs (J h β : ℝ) :
    tfim2PopulationGibbs (tfim2FullX J h β) (tfim2FullY J β) =
      ![(Real.exp (β * Real.sqrt (J ^ 2 + 4 * h ^ 2) / 2) : ℂ),
        (Real.exp (β * J / 2) : ℂ), (Real.exp (-(β * J) / 2) : ℂ),
        (Real.exp (-(β * Real.sqrt (J ^ 2 + 4 * h ^ 2)) / 2) : ℂ), 0, 0] := by
  funext i
  fin_cases i <;>
    simp [tfim2PopulationGibbs, tfim2PopulationEmbed, tfim2PopulationGibbsFour,
      tfim2PopulationEnergy, tfim2FullX, tfim2FullY, tfim2FullRadius]

/-- Literal exact kernel of the actual physical difference, with no real-vector restriction. -/
example (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) (z : Fin 6 → ℂ) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix J h β - tfim2FullDampedMatrix J h β).submatrix
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c •
        ![(Real.exp (β * Real.sqrt (J ^ 2 + 4 * h ^ 2) / 2) : ℂ),
          (Real.exp (β * J / 2) : ℂ), (Real.exp (-(β * J) / 2) : ℂ),
          (Real.exp (-(β * Real.sqrt (J ^ 2 + 4 * h ^ 2)) / 2) : ℂ), 0, 0] := by
  have hk := tfim2PopulationDifferenceBlock_kernel J h β hJ hh z
  rw [← tfim2PopulationGibbs_eq_full J h β, population_literal_gibbs] at hk
  exact hk

/-- Two different transition labels really do collide at the following physical point. -/
example : ((1, 0) : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4) ≠ (2, 1) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam 1 (Real.sqrt 2)) (1, 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu (tfim2FullLam 1 (Real.sqrt 2)) (2, 1) := by
  constructor
  · decide
  · have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    change (-1 : ℝ) - (-Real.sqrt (1 ^ 2 + 4 * (Real.sqrt 2) ^ 2)) = 1 - (-1)
    norm_num [hs, h9]

/-- A physical repeated-gap point, `R=3J`, needs no frequency-injectivity premise. -/
example (β : ℝ) :
    (((3 / 2 : ℂ) • tfim2FullPlainMatrix 1 (Real.sqrt 2) β -
        tfim2FullDampedMatrix 1 (Real.sqrt 2) β).submatrix
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)
      (![(0, 0), (1, 1), (2, 2), (3, 3), (0, 3), (3, 0)] : Fin 6 → Qatlib.Concepts.GibbsSource.SourceForms.FullCoord 4)).PosSemidef := by
  exact tfim2PopulationDifferenceBlock_posSemidef 1 (Real.sqrt 2) β
    (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
