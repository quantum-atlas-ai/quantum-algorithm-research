module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechTimeSource
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra

@[expose] public section

/-!
# Smoothness of the actual finite-dimensional time-phased DLL source

Only the real-time Bohr phases depend on time. In each complete Gram
coefficient their product is a scalar exponential of a frequency difference.
No Bohr sector is discarded, including coincident and zero frequencies.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι P : Type*}

/-- The finite complex Gram form with all of its time phases is smooth in real time. -/
theorem contDiff_wplainForm_bohrPhased [Fintype ι] (m : WithTop ℕ∞)
    (w : ι → ι → ℝ) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D) :
    ContDiff ℝ m (fun t : ℝ => Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm w ρ (bohrPhasedFamily ν t A) X) := by
  classical
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily, Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase]
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
  have ofReal : ContDiff ℝ m (fun s : ℝ => (s : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hphase : ContDiff ℝ m (fun t : ℝ => (↑((ν b - ν a) * t) : ℂ) * Complex.I) :=
    (ofReal.comp (show ContDiff ℝ m (fun t : ℝ => (ν b - ν a) * t) by fun_prop)).mul
      contDiff_const
  exact contDiff_const.mul ((Complex.contDiff_exp.comp hphase).mul contDiff_const)

/-- All finite Hermitian Hamiltonians and arbitrary finite proposals/complex inputs;
there is no regularity assumption on the source, and no sign restriction on β. -/
theorem contDiff_physicalDllTimePlainEnergy [Fintype P] (m : WithTop ℕ∞)
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (X : Operator D) :
    ContDiff ℝ m (fun t : ℝ => physicalDllTimePlainEnergy H hH β t A X) := by
  classical
  unfold physicalDllTimePlainEnergy dllGaussianPlainForm
  apply ContDiff.sum
  intro p _
  exact Complex.reCLM.contDiff.comp (contDiff_wplainForm_bohrPhased m _ _ _ _ _)

/-- The rescaled source in the quadrature variable u, at every order. -/
theorem contDiff_physicalDllTimePlainEnergy_scaled [Fintype P] (m : WithTop ℕ∞)
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (X : Operator D) :
    ContDiff ℝ m (fun u : ℝ => physicalDllTimePlainEnergy H hH β (β * u) A X) := by
  exact (contDiff_physicalDllTimePlainEnergy m H hH β A X).comp
    (show ContDiff ℝ m (fun u : ℝ => β * u) by fun_prop)

/-- The concrete C² premise needed for a dimensionless centroid Taylor estimate. -/
theorem contDiff_two_physicalDllTimePlainEnergy_scaled [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (X : Operator D) :
    ContDiff ℝ 2 (fun u : ℝ => physicalDllTimePlainEnergy H hH β (β * u) A X) :=
  contDiff_physicalDllTimePlainEnergy_scaled 2 H hH β A X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
