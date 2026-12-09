import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeEvolution
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechTimeSource
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgParentKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgDampedParentKernel
import QuantumAlgorithmResearch.GibbsParentHamiltonian.MatrixExponentialBridge
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! Combined strict literal consumers. Source bodies are preserved verbatim except imports. -/

/- Source: PhysicalTimeEvolutionRegression.lean; SHA256 8e86a50304b728a72ad49d2e99c9154a7953dc6cce54f3af40f6e5cce5fe82b1. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators

/- Literal original-coordinate, complete 3n-proposal consumer. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β t : ℝ) (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3,
      (dllGaussianPlainForm β (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH)
        (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH) t
          (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))) X).re) =
      (1 / (6 * (n : ℝ))) *
        physicalPauliFilteredGradient n H hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
            (bohrEvolution hH.eigenvalues (-t)
              (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH (thermalUnSandwich (hermGibbs H hH β) X)))) :=
  physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs hn H hH β t X

/- The same total-H Gibbs KMS pairing is preserved for arbitrary complex inputs. -/
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (Y Z : Operator D) :
    kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
          (bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y)))
        (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
          (bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Z))) =
      kmsInner (hermGibbs H hH β) Y Z :=
  kmsInner_physicalRealTimeEvolution H hH β t Y Z

#print axioms physicalDllTimePlainEnergy_eq_filteredGradient_all_inputs
#print axioms kmsInner_physicalRealTimeEvolution

/- Source: SechTimeSourceRegression.lean; SHA256 f71d63a89ed94f39b3ee3fdeb666102db362d4fca1c6dfbf02d3444c9d7a3546. -/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators

/- The actual density and Fourier transform, with all constants exposed. -/
example (β : ℝ) (hβ : 0 < β) (ν : ℝ) :
    (∫ t : ℝ, ((1 / (β * Real.cosh (2 * Real.pi * t / β)) : ℝ) : ℂ) *
      Complex.exp (((ν * t : ℝ) : ℂ) * Complex.I)) =
      ((1 / (2 * Real.cosh (β * ν / 4)) : ℝ) : ℂ) :=
  integral_sechTimeDensity_bohrPhase hβ ν

example (β : ℝ) (hβ : 0 < β) :
    (∫ t : ℝ, 1 / (β * Real.cosh (2 * Real.pi * t / β))) = 1 / 2 :=
  integral_sechTimeDensity hβ

/- Real source weights, repeated frequencies, and arbitrary complex inputs. -/
example {D : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]
    (β : ℝ) (hβ : 0 < β) (w : P → ι → ι → ℝ)
    (ρ : Operator D) (ν : P → ι → ℝ) (A : P → ι → Operator D) (X : Operator D) :
    (∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (w p) β ρ (ν p) (A p) X).re) =
      ∫ t : ℝ, (2 * (1 / (β * Real.cosh (2 * Real.pi * t / β)))) *
        ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (w p) ρ (fun a =>
          Complex.exp ((((ν p a) * t : ℝ) : ℂ) * Complex.I) • A p a) X).re :=
  sum_wdampedForm_re_eq_sechAverage hβ w ρ ν A X

/- The full normalized physical 3n source, every original complex matrix X,
   and the original time density of mass 1/2. -/
example (n : ℕ) (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3,
      (dllGaussianDampedForm β (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) X).re) =
      (1 / (3 * (n : ℝ))) * ∫ t : ℝ,
        (1 / (β * Real.cosh (2 * Real.pi * t / β))) *
          physicalPauliFilteredGradient n H hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
              (bohrEvolution hH.eigenvalues (-t)
                (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH
                  (thermalUnSandwich (hermGibbs H hH β) X)))) :=
  physicalDllDampedEnergy_eq_halfMassSechGradient_all_inputs hn hβ H hH X

#print axioms integral_sechTimeDensity_bohrPhase
#print axioms integral_sechTimeDensity
#print axioms wdampedForm_eq_sechAverage
#print axioms sum_wdampedForm_re_eq_sechAverage
#print axioms physicalDllDampedEnergy_eq_halfMassSechGradient_all_inputs

/- Source: CkgKernelRegression.lean; SHA256 b1623e8e33be7aebca3d89095ae6384d81394225009df492c6d097cd4001d2c9. -/

open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

/- No injective-frequency hypothesis: coincident labels are retained. -/
example {D m : ℕ} {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : Fin m → ℝ) (A : Fin m → Operator D) (X : Operator D)
    (hzero : (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0) :
    parentFactor ρ (∑ a : Fin m, A a) X = 0 :=
  ckgSourcePlainForm_parentFactor_sum_eq_zero hβ ρ ν A X hzero

/- An equal-frequency cancellation must not be upgraded to individual factors. -/
example {D : ℕ} (β v : ℝ) (ρ B X : Operator D) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ (fun _ : Fin 2 => v) ![B, -B] X = 0 := by
  simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, Fin.sum_univ_two, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_neg,
    Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_neg_right]

/- The actual complete Pauli source, in the original matrix coordinates. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β)
        (fun a : Fin (Fintype.card (Fin n → ZMod 2)) ×
          Fin (Fintype.card (Fin n → ZMod 2)) => hH.eigenvalues a.1 - hH.eigenvalues a.2)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p)) X).re) = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X

/- A completely degenerate Hamiltonian is included by the same source theorem. -/
example (n : ℕ) (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgPlainEnergy (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
        (Matrix.isHermitian_zero) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs
        (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) Matrix.isHermitian_zero β) :=
  physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn 0 Matrix.isHermitian_zero hβ X

/- Zero energy is strict away from the same Gibbs line, without a uniform gap constant. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ∀ c : ℂ, X ≠ c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply physicalLocalPauliCkgPlainEnergy_pos_off_gibbs hn H hH hβ X
  rintro ⟨c, hc⟩
  exact hX c hc

#print axioms ckgSourcePlainForm_eq_zero_iff_frequencyGroups
#print axioms ckgSourcePlainForm_parentFactor_sum_eq_zero
#print axioms physicalLocalPauliCkgPlainEnergy_eq_zero_iff
#print axioms physicalLocalPauliCkgPlainEnergy_pos_off_gibbs

/- Source: CkgParentKernelRegression.lean; SHA256 904961632b82bcace2b505129f37934ac582d9cfb51f3420d4bff239eb7f85ef. -/

open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

/- Literal complete parent: actual spectrum, every local Pauli, and every source cross term. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3,
      Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin (Fintype.card (Fin n → ZMod 2)) ×
            Fin (Fintype.card (Fin n → ZMod 2)) =>
          Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hH.eigenvalues a.1 - hH.eigenvalues a.2)
            (hH.eigenvalues b.1 - hH.eigenvalues b.2))
        (hermGibbs H hH β)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliCkgPlainParentOp_eq_zero_iff hn H hH hβ X

/- The result is an actual equality of complex linear-map kernels. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} :=
  physicalLocalPauliCkgPlainParentOp_ker hn H hH hβ

#print axioms physicalCkgPlainEnergy_eq_parentOp
#print axioms physicalLocalPauliCkgPlainParentOp_eq_zero_iff
#print axioms physicalLocalPauliCkgPlainParentOp_ker

/- Source: CkgDampedKernelRegression.lean; SHA256 3af78fc4845defd8c873b62e1a20ffc55f029b1a2c174758e4df41945d90f3af. -/

open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

/- The actual source kernel equivalence has no injectivity or Fourier/PSD hypothesis. -/
example {D m : ℕ} {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : Fin m → ℝ) (A : Fin m → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = 0 ↔
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A X).re = 0 :=
  ckgSourceDampedForm_eq_zero_iff_plain hβ ρ ν A X

/- Literal original 3n damped parent, including the factor two and every frequency pair. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (X : Operator (Fintype.card (Fin n → ZMod 2))) :
    (∑ p : Fin n × Fin 3, (2 : ℂ) •
      Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp
        (fun a b : Fin (Fintype.card (Fin n → ZMod 2)) ×
            Fin (Fintype.card (Fin n → ZMod 2)) =>
          Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (hH.eigenvalues a.1 - hH.eigenvalues a.2)
            (hH.eigenvalues b.1 - hH.eigenvalues b.2) *
          Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ((hH.eigenvalues a.1 - hH.eigenvalues a.2) -
            (hH.eigenvalues b.1 - hH.eigenvalues b.2)))
        (hermGibbs H hH β)
        (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p))) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliCkgDampedParentOp_eq_zero_iff hn H hH hβ X

/- Both original source parents have exactly the same linear-map kernel. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      LinearMap.ker (physicalCkgPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) :=
  physicalLocalPauliCkgDampedParentOp_ker_eq_plain hn H hH hβ

#print axioms ckgSourceDampedForm_eq_zero_iff_plain
#print axioms physicalLocalPauliCkgDampedEnergy_eq_zero_iff
#print axioms physicalCkgDampedEnergy_eq_parentOp
#print axioms physicalLocalPauliCkgDampedParentOp_ker
#print axioms physicalLocalPauliCkgDampedParentOp_ker_eq_plain

/- The existing Gibbs object is the actual normalized power-series matrix exponential. -/
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    hermGibbs H hH β =
      (Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)))⁻¹ •
        NormedSpace.exp (((-β : ℝ) : ℂ) • H) :=
  hermGibbs_eq_normalized_matrixExp H hH β

/- Full original matrix flow, with +it on the left and -it on the right. -/
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (t : ℝ) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
        (bohrEvolution hH.eigenvalues t (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH X)) =
      NormedSpace.exp (((t : ℂ) * Complex.I) • H) * X *
        NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • H) :=
  physicalRealTimeEvolution_eq_matrixExp_conj H hH t X

/- The actual complete damped parent kernel, expressed using exp(-beta H)/trace. -/
example (n : ℕ) (hn : 0 < n)
    (H : Operator (Fintype.card (Fin n → ZMod 2))) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (physicalCkgDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {(CFC.sqrt
        ((Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • H)))⁻¹ •
          NormedSpace.exp (((-β : ℝ) : ℂ) • H)))} := by
  rw [← hermGibbs_eq_normalized_matrixExp H hH β]
  exact physicalLocalPauliCkgDampedParentOp_ker hn H hH hβ

#print axioms hermGibbs_eq_normalized_matrixExp
#print axioms physicalRealTimeEvolution_eq_matrixExp_conj
