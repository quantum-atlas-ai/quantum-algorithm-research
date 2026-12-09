import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianThermalContraction
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.ParentSuperoperator
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCellMatrices
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClusterColumns


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsGaussianThermalContractionRegression

set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- All entries of arbitrary-size actual Hermitian inputs are covered. -/
theorem arbitrary_dimension_sharp {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
      (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re ≤
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re :=
  GaussianThermalContraction.sharp_physicalFilteredProposal_hsSquare_le H hH β A hA

theorem arbitrary_dimension_flat {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hA : A.IsHermitian) :
    sourceHSNorm (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A)) ≤
      sourceHSNorm A :=
  GaussianThermalContraction.flat_physicalFilteredProposal_sourceHSNorm_le H hH β A hA

/-- Neither beta nonzero nor a simple spectrum is supplied. -/
theorem zero_temperature_parameter {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (A : Operator D) (hA : A.IsHermitian) :
    sourceHSNorm (sharp (hermGibbs H hH 0) (physicalFilteredProposal H hH 0 A)) ≤
      sourceHSNorm A :=
  GaussianThermalContraction.sharp_physicalFilteredProposal_sourceHSNorm_le H hH 0 A hA

theorem exact_full_parent_factor_trace {D : ℕ}
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    (∑ i, ∑ j, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))
      (parentFactor (hermGibbs H hH β) (physicalFilteredProposal H hH β A) (matUnit i j 1))).re) =
      (D : ℝ) *
        ((Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
          (sharp (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re +
         (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))
          (flat (hermGibbs H hH β) (physicalFilteredProposal H hH β A))).re) -
      2 * Complex.normSq (Matrix.trace A) :=
  GaussianThermalContraction.sum_parentFactor_matrixUnit_square H hH β A

/-- The source family is the actual existing normalized Pauli implementation. -/
theorem arbitrary_qubit_number_trace {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)))).re ≤
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n : ℝ)^2 :=
  GaussianThermalContraction.physicalLocalPauliDllPlainParent_trace_le hn H hH β

theorem two_qubit_trace_sixteen
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)))).re ≤ 16 :=
  GaussianThermalContraction.physicalTwoQubitDllPlainParent_trace_le_sixteen H hH β

/-- All permutations, energy collisions, and signed beta remain quantified. -/
theorem actual_three_level_trace
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (E : Fin 3 → ℝ) (β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp (ThreeLevelPhysicalBridge.spectralHamiltonian σ E)
        (ThreeLevelPhysicalBridge.spectralHamiltonian_isHermitian σ E) β
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)))).re ≤ 16 :=
  GaussianThermalContraction.threeLevelDllPlainParent_trace_le_sixteen σ E β

theorem scalar_hamiltonian_trace
    (σ : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster.Perm) (e β : ℝ) :
    (Matrix.trace (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceSuperMatrix
      (physicalDllPlainParentOp (ThreeLevelPhysicalBridge.spectralHamiltonian σ (fun _ => e))
        (ThreeLevelPhysicalBridge.spectralHamiltonian_isHermitian σ (fun _ => e)) β
        (fun k : Fin 6 => Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale 2 • Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelWordDual.source k)))).re ≤ 16 :=
  GaussianThermalContraction.threeLevelDllPlainParent_trace_le_sixteen σ (fun _ => e) β

/-- A non-Hermitian matrix unit really violates the source-contraction extension. -/
theorem nonHermitian_extension_fails :
    let lam : Fin 2 → ℝ := ![0, 1]
    let A : Operator 2 := matUnit 1 0 1
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner A A).re <
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (flat (gibbsDiag lam 1)
          (bohrMultiplier lam (fun ν => (dllGaussianFilter 1 ν : ℂ)) A))
        (flat (gibbsDiag lam 1)
          (bohrMultiplier lam (fun ν => (dllGaussianFilter 1 ν : ℂ)) A))).re :=
  GaussianThermalContraction.nonHermitian_gain_amplification

#print axioms arbitrary_dimension_sharp
#print axioms arbitrary_dimension_flat
#print axioms zero_temperature_parameter
#print axioms exact_full_parent_factor_trace
#print axioms arbitrary_qubit_number_trace
#print axioms two_qubit_trace_sixteen
#print axioms actual_three_level_trace
#print axioms scalar_hamiltonian_trace
#print axioms nonHermitian_extension_fails

end

end QuantumAlgorithmResearchTests.GibbsGaussianThermalContractionRegression
