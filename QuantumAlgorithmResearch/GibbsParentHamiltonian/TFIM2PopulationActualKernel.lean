module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationEntries
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2PopulationKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs

@[expose] public section

/-! # Exact Gibbs kernel of the actual physical six-dimensional block

The finite positive model is connected to the actual full-parent entries
before its kernel theorem is used. Its Gibbs line is explicitly identified
with the restriction of the already defined complete physical Gibbs vector.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem tfim2PopulationGibbs_eq_full (J h β : ℝ) :
    tfim2PopulationGibbs (tfim2FullX J h β) (tfim2FullY J β) =
      fun i => tfim2FullGibbsVector J h β (tfim2PopulationCoord i) := by
  funext i
  fin_cases i <;>
    simp [tfim2PopulationGibbs, tfim2PopulationEmbed, tfim2PopulationGibbsFour,
      tfim2PopulationEnergy, tfim2PopulationCoord, tfim2FullGibbsVector,
      Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector, Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, tfim2FullLam, tfim2FullX,
      tfim2FullY, tfim2FullRadius]

/-- The actual population--coherence comparison block has precisely the
restricted full Gibbs line as its kernel over the complex numbers. -/
theorem tfim2PopulationDifferenceBlock_kernel (J h β : ℝ)
    (hJ : 0 < J) (hh : 0 < h) (z : Fin 6 → ℂ) :
    tfim2PopulationDifferenceBlock J h β *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • (fun i => tfim2FullGibbsVector J h β (tfim2PopulationCoord i)) := by
  rw [← tfim2PopulationGibbs_eq_full J h β,
    tfim2PopulationDifferenceBlock_eq_closed J h β hJ hh,
    ← tfim2PopulationModel_eq_closed]
  exact tfim2PopulationModel_kernel _ _ _ _ _ (tfim2OddS_pos J h β) z

end QuantumAlgorithmResearch.GibbsParentHamiltonian
