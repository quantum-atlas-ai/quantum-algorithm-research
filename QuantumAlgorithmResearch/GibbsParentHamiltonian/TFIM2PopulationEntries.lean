module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationEntryModel
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2ThermalEntry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Positivity of the actual complete six-dimensional population block

The actual six-Pauli Gram entry formula, its shared actual Theta identity,
and the exact proposal contraction are all consumed here. The resulting
theorem concerns the complete physical comparison submatrix; its entry
identity or positivity is never accepted as a hypothesis.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Exact physical source bridge on all thirty-six original sector entries. -/
theorem tfim2PopulationDifferenceBlock_eq_entryModel (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) :
    tfim2PopulationDifferenceBlock J h β =
      tfim2PopulationDifferenceEntryModel (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) := by
  ext i j
  change tfim2FullDifferenceMatrix J h β (tfim2PopulationCoord i)
    (tfim2PopulationCoord j) = _
  rw [tfim2FullDifferenceMatrix_thermal_entry J h β hJ hh]
  dsimp only
  rw [tfim2PopulationCross_actual J h hJ hh i j]
  have ht : tfim2ThermalLam (tfim2FullX J h β) (tfim2FullY J β) =
      tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) := rfl
  rw [ht]
  unfold tfim2PopulationDifferenceEntryModel tfim2PopulationPlainEntryModel
    tfim2PopulationCrossRate
  dsimp only
  rw [tfim2PopulationDamping_eq_frequency (tfim2FullX J h β) (tfim2FullY J β) i j]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullNu]
  have ha :
      ((tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord j).1 -
        tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord i).1) -
       (tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord j).2 -
        tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord i).2)) / 4 =
      (tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord j).1 -
        tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord i).1 -
        tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord j).2 +
        tfim2PopulationEnergy (tfim2FullX J h β) (tfim2FullY J β) (tfim2PopulationCoord i).2) / 4 := by
    ring
  rw [ha]

/-- The actual physical block equals the closed matrix whose positive
rank-one decomposition was proved independently of physical substitutions. -/
theorem tfim2PopulationDifferenceBlock_eq_closed (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) :
    tfim2PopulationDifferenceBlock J h β =
      tfim2PopulationClosed (tfim2FullX J h β) (tfim2FullY J β)
        (tfim2FullU J h) (tfim2FullT J h) (tfim2OddS J h β) := by
  rw [tfim2PopulationDifferenceBlock_eq_entryModel J h β hJ hh,
    tfim2PopulationDifferenceEntryModel_eq_closed, tfim2PopulationS_actual]

/-- Positivity on all complex six-dimensional directions, including both
coherences and their population cross terms, for the actual physical parents. -/
theorem tfim2PopulationDifferenceBlock_posSemidef (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) :
    (tfim2PopulationDifferenceBlock J h β).PosSemidef := by
  rw [tfim2PopulationDifferenceBlock_eq_closed J h β hJ hh]
  exact tfim2PopulationClosed_posSemidef _ _ _ _ _ (tfim2OddS_pos J h β)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
