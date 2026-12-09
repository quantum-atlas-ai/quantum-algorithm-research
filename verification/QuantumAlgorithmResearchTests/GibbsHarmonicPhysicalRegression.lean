import QuantumAlgorithmResearch.GibbsParentHamiltonian.TwoLevelThreeTime
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PositiveHarmonicParent
import QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Fully instantiate the physical XX+ZI model at every positive temperature.
The energies and all six original Gaussian-filtered proposals are fixed. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open QuantumAlgorithmResearchTests.GibbsEvenComparisonModelRegression
open scoped BigOperators
namespace QuantumAlgorithmResearchTests.GibbsHarmonicPhysicalRegression

theorem xzInteracting_square : let H := pauliProductHamiltonian xz2W xz2J
    H*H = (2:ℂ) • (1:Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) := by
  dsimp only
  rw [xz2Pauli_eq]
  let A := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0,0)
  let B := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1,0)
  let C := Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0,2)
  have hab : A*B=B*A := (localPauliMatrix_commute_of_ne_site (0,0) (1,0) (by norm_num)).eq
  have hbc : B*C=C*B := (localPauliMatrix_commute_of_ne_site (1,0) (0,2) (by norm_num)).eq
  have hca : C*A= -(A*C) := by
    simpa [C,A,localPauliMatrix_x,localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 2 0
  have hA : A*A = 1 := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul _ _
  have hB : B*B = 1 := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul _ _
  have hC : C*C = 1 := Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul _ _
  have ht : (A*B)*(A*B) = 1 := by
    calc
      _ = A*(B*A)*B := by noncomm_ring
      _ = (A*A)*(B*B) := by rw [← hab]; noncomm_ring
      _ = _ := by rw [hA,hB,Matrix.one_mul]
  have hanti : C*(A*B) = -((A*B)*C) := by
    rw [← Matrix.mul_assoc,hca,neg_mul,Matrix.mul_assoc,← hbc,← Matrix.mul_assoc]
  change (A*B+C)*(A*B+C) = _
  calc
    _ = (A*B)*(A*B)+((A*B)*C+C*(A*B))+C*C := by noncomm_ring
    _ = 1+1 := by rw [ht,hanti,add_neg_cancel,add_zero,hC]
    _ = _ := by rw [two_smul]

/-- No cutoff on x, no assumed energy error, and no assumption on Bohr support. -/
example {β : ℝ} (hb : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X =
      physicalDllNodeEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) (fun j => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeClockWeight β (2*Real.sqrt 2) j)
        (threeClockTime β (2*Real.sqrt 2)) X := by
  apply physicalScalarSquare_threeTime_exact _ _ (by positivity) hb
  have h : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [h]
  exact xzInteracting_square

#print axioms physicalTwoLevel_threeTime_exact
#print axioms physicalHarmonicClock_exact_times
#print axioms PositiveHarmonicClock.energy_eq
#print axioms PositiveHarmonicClock.gap_eq
#print axioms clock_card_of_nonzero_harmonic_readings
end QuantumAlgorithmResearchTests.GibbsHarmonicPhysicalRegression
