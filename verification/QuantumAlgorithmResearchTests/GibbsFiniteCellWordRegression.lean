import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteCellWordGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict consumers of literal finite-word recovery in the original physical
model. The positive-gap examples use the actual least positive parent spectrum.
The explicit two-qubit energy coefficient is checked separately from any absolute
Poincare floor. Both nonempty and empty proposal families are exercised. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsFiniteCellWord

open QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n D : ℕ} {A : Type*} [Fintype A]

example [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (X : Operator D) :
    ‖physicalFilteredProposal H hH β X‖ ≤ ‖X‖ :=
  physicalFilteredProposal_opNorm_le H hH β X

example [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hH.eigenvalues i) (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (U V : Operator D) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖sharp (hermGibbs H hH β) U‖ * ‖flat (hermGibbs H hH β) V‖ ≤
      Real.exp (|β| * (hi-lo)/2) :=
  finiteCell_hermGibbs_prefix_suffix_cost H hH β lo hi hlo hhi U V hU hV

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    {L : ℕ} (hl : ∀ p j, (C.words p j).length ≤ L)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ) * (L : ℝ)^2 * B^2 * Real.exp (|β| * (hi-lo))) *
        physicalPauliFilteredGradient n H hH β Y :=
  C.gradient_recovery_spectral_width hc hl lo hi hlo hhi Y

example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    {L : ℕ} (hl : ∀ p j, (C.words p j).length ≤ L)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) *
        ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ^ 2 ≤
      (3 * (n : ℝ)) * (B * finiteCellQuarterCost (hermGibbs H hH β) * L) ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) :=
  C.energy_coercivity hn hc hl Y

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    ‖kmsCommutatorVector (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖ ^ 2 ≤
      (4608 * B^2 * Real.exp (|β| * (hi-lo))) *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2)
          (thermalSandwich (hermGibbs H hH β) Y) :=
  C.two_qubit_energy_spectral_width hc hl lo hi hlo hhi Y

example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hc : ∀ p, physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y =
      Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    ∃ c : ℂ, Y = c • 1 :=
  C.filtered_commutant hn Y hc

example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  C.zero_iff hn X

example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  C.actual_positive_gap hn

example (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) :=
  C.actual_form_gap hn

example (ρ Y : Operator D) (c : ℂ)
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt ρ) (thermalSandwich ρ Y) = 0) :
    kmsNorm ρ Y ^ 2 ≤ kmsNorm ρ (Y-c • 1) ^ 2 :=
  finiteCell_gibbs_scalar_projection ρ Y c horth

-- These examples construct actual certificate data, with no supplied recovery hypothesis.
example (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH 0 :=
  (finiteCellPauliWordCertificate_zero n H hH).actual_positive_gap hn

example (hn : 0 < n) (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap n 0 Matrix.isHermitian_zero β :=
  (finiteCellPauliWordCertificate_zero_hamiltonian n β).actual_positive_gap hn

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (p : Fin n × Fin 3) :
    (finiteCellPauliWordCertificate_zero n H hH).words p () = [p] ∧
      (finiteCellPauliWordCertificate_zero n H hH).coefficients p () = 1 :=
  ⟨rfl, rfl⟩

-- At zero sites a certificate exists, but the actual empty positive spectrum has gap zero.
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ) :
    physicalLocalPauliDllPlainPositiveGap 0 H hH β = 0 :=
  physicalLocalPauliDllPlainPositiveGap_zero_sites H hH β


example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    8 * (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Y-(Matrix.trace Y/4) • 1) (Y-(Matrix.trace Y/4) • 1)).re ≤
      ∑ p : Fin 2 × Fin 3, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p)).re :=
  finiteCell_twoQubit_original_tracial_poincare Y

example {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} (hρ : ρ.PosDef)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt ρ) (thermalSandwich ρ Y) = 0) :
    8 * kmsNorm ρ Y^2 ≤ finiteCellQuarterCost ρ^2 *
      ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) Y‖^2 :=
  finiteCell_twoQubit_kms_poincare hρ Y horth

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2))
    (horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (CFC.sqrt (hermGibbs H hH β)) X = 0) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re ≤ (576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  C.two_qubit_coercivity_quarterCost hc hl X horth

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8) :
    1 / (576 * B^2 * finiteCellQuarterCost (hermGibbs H hH β)^4) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_quarterCost hB hc hl

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B a : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (hcost : finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (a/2)) :
    Real.exp (-2*a) / (576 * B^2) ≤ physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_exp hB hc hl hcost


example [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hH.eigenvalues i) (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    finiteCellQuarterCost (hermGibbs H hH β) ≤ Real.exp (|β| * (hi-lo)/2) :=
  finiteCellQuarterCost_le_spectral_width H hH β lo hi hlo hhi

example {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 8)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (576 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_spectral_width hB hc hl lo hi hlo hhi

example
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} {L : ℕ} (hL : 0 < L) (hB : 0 < B)
    (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ L)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (9 * (L : ℝ)^2 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_gap_lower_spectral_width_length hL hB hc hl lo hi hlo hhi

example
    {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)} {hH : H.IsHermitian} {β : ℝ}
    (C : FiniteCellPauliWordCertificate 2 H hH β A)
    {B : ℝ} (hB : 0 < B) (hc : ∀ p, ∑ j, ‖C.coefficients p j‖ ≤ B)
    (hl : ∀ p j, (C.words p j).length ≤ 2)
    (lo hi : ℝ) (hlo : ∀ i, lo ≤ hH.eigenvalues i)
    (hhi : ∀ i, hH.eigenvalues i ≤ hi) :
    Real.exp (-2*(|β| * (hi-lo))) / (36 * B^2) ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  C.two_qubit_degree_two_gap hB hc hl lo hi hlo hhi

end QuantumAlgorithmResearchTests.GibbsFiniteCellWord
