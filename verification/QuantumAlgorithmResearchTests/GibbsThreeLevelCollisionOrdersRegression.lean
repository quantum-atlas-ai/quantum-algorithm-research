import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrderCoordinates
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelCollisionRelabeling
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Exact permutations and physical-Hamiltonian consumers for the new face families. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant ThreeLevelPhysicalBridge ThreeLevelCollisionRelabeling
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201 Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120
open Matrix

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionOrdersRegression

set_option autoImplicit false
set_option warningAsError true

theorem order201_coordinates (i : Fin 3) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 i = ![2,0,1] i :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201_apply i

theorem order120_coordinates (i : Fin 3) : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 i = ![1,2,0] i :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_apply i

theorem low201_partner_actual_hamiltonian (β s : ℝ) :
    spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order021 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) =
      spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201_lowSwap] using spectralHamiltonian_lowSwap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β s

theorem high201_partner_actual_hamiltonian (β S : ℝ) :
    spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) =
      spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) :=
  spectralHamiltonian_highSwap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order201 β S

theorem low120_partner_actual_hamiltonian (β s : ℝ) :
    spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder201.order210 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) =
      spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β 0 s) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_lowSwap] using spectralHamiltonian_lowSwap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β s

theorem high120_partner_actual_hamiltonian (β S : ℝ) :
    spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCollisionRelabeling.order102 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) =
      spectralHamiltonian Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.physicalEnergies β S 0) := by
  simpa only [Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120_highSwap] using spectralHamiltonian_highSwap Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 β S

#print axioms order201_coordinates
#print axioms order120_coordinates
#print axioms low201_partner_actual_hamiltonian
#print axioms high201_partner_actual_hamiltonian
#print axioms low120_partner_actual_hamiltonian
#print axioms high120_partner_actual_hamiltonian

end QuantumAlgorithmResearchTests.GibbsThreeLevelCollisionOrdersRegression
