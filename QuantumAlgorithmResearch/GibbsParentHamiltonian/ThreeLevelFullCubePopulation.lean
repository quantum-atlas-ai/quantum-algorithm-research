import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubeSource
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionCoverage
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations

/-!
# The physical population bound for every three-level ordering

The complete two-column source is reduced to the exact summed Hilbert--Schmidt
Gram of the three original spectral edges. All six ordered projector labels
retain their signs. Physical Gaussian cross gains and rational complex square
bounds give raw constant20 and normalized constant5/3, for every nonnegative
spacing pair and every complex population input. No finite PSD premise is used.
The estimate is not asserted on the larger relaxed five-dimensional cube.
-/


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePopulation
open ThreeLevelInvariant
open ThreeLevelCollisionRelabeling
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
noncomputable section

theorem baseEdge_parts (i : Fin 3) (k : Fin 6) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.baseEdge i k =
    ![-Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Real k)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02Imag k),
      Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Real k)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01Imag k),
      -Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge12Real k)
        (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge12Imag k)] i := by
  simp only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge01_parts,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge02_parts,
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120LowSourceTables.edge12_parts]
  fin_cases i <;>
    simp [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelFullCubePopulation.baseEdge, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.edge, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.spectralProjectors, Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_apply]

end
end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePopulation
