import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalConvolvedTimeLaw
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight


open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- A dimensionless constant profile under the actual pushforward has mass one. -/
example {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∫ _ : ℝ, c ∂physicalConvolvedTimeLaw β) = c := by
  let :=  physicalConvolvedTimeLaw_probability hβ
  simp

/-- A flat physical time energy retains exactly the outer proposal weight. -/
example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) (e : ℝ)
    (he : ∀ t : ℝ, physicalDllTimePlainEnergy H hH β t A X = e) :
    physicalCkgDampedEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * e := by
  let :=  physicalConvolvedTimeLaw_probability hβ
  rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw H hH hβ]
  simp only [he]
  simp

#print axioms sum_ckgDamped_re_eq_gaussianSech_timeAverage
#print axioms physicalCkgDampedEnergy_eq_gaussianSech_timeAverage
#print axioms normalizedPhysicalSechLaw_probability
#print axioms integral_normalizedPhysicalSechLaw
#print axioms physicalConvolvedTimeLaw_probability
#print axioms physicalCkgDampedEnergy_eq_convolvedTimeLaw
