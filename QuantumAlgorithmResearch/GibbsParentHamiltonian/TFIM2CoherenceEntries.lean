module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThermalEntry
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceEntryModel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight

@[expose] public section

/-! # Actual full-parent coherence blocks and their transpose decomposition

Each left side is a submatrix of `(3/2) H0 - Hg` for the actual complete
four-level source Gram, all six unnormalized local Paulis, and the physical
half. The representation is obtained by consuming the proved source entry
formula, actual proposal contractions, and actual Theta identity.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators

theorem tfim2CohMinusBlock_eq_entryModel (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohMinusBlock J h β =
      tfim2CohDifferenceEntryModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) tfim2CohMinusCoord
        (tfim2CohMinusCross (tfim2FullU J h) (tfim2FullT J h)) := by
  ext i j
  change tfim2FullDifferenceMatrix J h β (tfim2CohMinusCoord i) (tfim2CohMinusCoord j) = _
  rw [tfim2FullDifferenceMatrix_thermal_entry J h β hJ hh,
    tfim2CohMinusCross_actual J h hJ hh]
  rfl

theorem tfim2CohPlusBlock_eq_entryModel (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohPlusBlock J h β =
      tfim2CohDifferenceEntryModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) tfim2CohPlusCoord
        (tfim2CohPlusCross (tfim2FullU J h) (tfim2FullT J h)) := by
  ext i j
  change tfim2FullDifferenceMatrix J h β (tfim2CohPlusCoord i) (tfim2CohPlusCoord j) = _
  rw [tfim2FullDifferenceMatrix_thermal_entry J h β hJ hh,
    tfim2CohPlusCross_actual J h hJ hh]
  rfl

/-- The six distinct entries of the first actual four-dimensional sector. -/
theorem tfim2CohMinusBlock_eq_closed (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohMinusBlock J h β =
      tfim2CohMinusClosed (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) := by
  rw [tfim2CohMinusBlock_eq_entryModel J h β hJ hh, tfim2CohMinusEntry_eq_closed]

/-- The six distinct entries of the second actual four-dimensional sector. -/
theorem tfim2CohPlusBlock_eq_closed (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohPlusBlock J h β =
      tfim2CohPlusClosed (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) := by
  rw [tfim2CohPlusBlock_eq_entryModel J h β hJ hh, tfim2CohPlusEntry_eq_closed]

/-- Equation (20) for the actual `E01,E10,E13,E31` source block. -/
theorem tfim2CohMinusBlock_conjugate (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohTransposeBasisᴴ * tfim2CohMinusBlock J h β * tfim2CohTransposeBasis =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohJoin
        (tfim2CohXYMinus (tfim2FullX J h β) (tfim2FullY J β)
            (tfim2FullT J h) (tfim2FullU J h) 1 +
          tfim2CohZ (tfim2FullX J h β) (tfim2FullT J h) (tfim2FullU J h) 1
            (Real.exp (-((tfim2FullY J β) ^ 2) - tfim2FullY J β)))
        (tfim2CohXYMinus (tfim2FullX J h β) (tfim2FullY J β)
            (tfim2FullT J h) (tfim2FullU J h) (-1) +
          tfim2CohZ (tfim2FullX J h β) (tfim2FullT J h) (tfim2FullU J h) (-1)
            (Real.exp (-((tfim2FullY J β) ^ 2) - tfim2FullY J β))) := by
  rw [tfim2CohMinusBlock_eq_closed J h β hJ hh, tfim2CohMinusClosed_conjugate]

/-- Equation (20) for the actual `E02,E20,E23,E32` source block. -/
theorem tfim2CohPlusBlock_conjugate (J h β : ℝ) (hJ : 0 < J) (hh : 0 < h) :
    tfim2CohTransposeBasisᴴ * tfim2CohPlusBlock J h β * tfim2CohTransposeBasis =
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) • tfim2CohJoin
        (tfim2CohXYPlus (tfim2FullX J h β) (tfim2FullY J β)
            (tfim2FullT J h) (tfim2FullU J h) 1 +
          tfim2CohZ (tfim2FullX J h β) (tfim2FullT J h) (tfim2FullU J h) 1
            (Real.exp (-((tfim2FullY J β) ^ 2) + tfim2FullY J β)))
        (tfim2CohXYPlus (tfim2FullX J h β) (tfim2FullY J β)
            (tfim2FullT J h) (tfim2FullU J h) (-1) +
          tfim2CohZ (tfim2FullX J h β) (tfim2FullT J h) (tfim2FullU J h) (-1)
            (Real.exp (-((tfim2FullY J β) ^ 2) + tfim2FullY J β))) := by
  rw [tfim2CohPlusBlock_eq_closed J h β hJ hh, tfim2CohPlusClosed_conjugate]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
