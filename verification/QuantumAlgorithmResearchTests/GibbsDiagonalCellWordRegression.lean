import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteCellWordClockGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict physical consumers for the explicit diagonal-cell construction.
All four energies and beta are genuine inputs; no filtered commutant,
recovery identity, kernel, or gap is supplied by the consumer. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsDiagonalCellWordRegression
set_option maxRecDepth 10000
noncomputable section

open DiagonalCell

example (E : Fin 4 → ℝ) (β : ℝ) :
    FiniteCellPauliWordCertificate 2 (hamiltonian E) (hermitian E) β (Fin 2) :=
  certificate E β

example (E : Fin 4 → ℝ) (β : ℝ) (p : Fin 2 × Fin 3) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 p =
      recoveryWordRow
        (fun j => physicalFilteredProposal (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 j))
        ((certificate E β).words p) ((certificate E β).coefficients p) :=
  (certificate E β).original_rows p

example (E : Fin 4 → ℝ) (β lo hi : ℝ)
    (hlo : ∀ i, lo ≤ E i) (hhi : ∀ i, E i ≤ hi) (p : Fin 2 × Fin 3) :
    ∑ a, ‖(certificate E β).coefficients p a‖ ≤ Real.exp ((|β| * (hi-lo))^2/8) :=
  certificate_coefficient_width E β lo hi hlo hhi p

example (E : Fin 4 → ℝ) (β : ℝ) (p : Fin 2 × Fin 3) (a : Fin 2) :
    ((certificate E β).words p a).length ≤ 2 :=
  certificate_length E β p a

example (E : Fin 4 → ℝ) (β : ℝ) :
    Real.exp (-2*(|β| * energyWidth E) - (|β| * energyWidth E)^2/4)/36 ≤
      physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  actual_gap_floor E β

example (E : Fin 4 → ℝ) (β : ℝ) :
    0 < physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  actual_positive_gap E β

example (E : Fin 4 → ℝ) (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainParentOp (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (hamiltonian E) (hermitian E) β) :=
  (certificate E β).parent_zero_iff (by decide) X

example (E : Fin 4 → ℝ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (physicalDllPlainEnergy (hamiltonian E) (hermitian E) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2))
      (CFC.sqrt (hermGibbs (hamiltonian E) (hermitian E) β))
      (physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) β) :=
  actual_form_gap E β

/-- A repeated-level, non-scalar cell, at every real inverse temperature. -/
example (β : ℝ) :
    Real.exp (-2*|β| - β^2/4)/36 ≤
      physicalLocalPauliDllPlainPositiveGap 2
        (hamiltonian ![0,0,1,1]) (hermitian ![0,0,1,1]) β := by
  have hl (i : Fin 4) : (0 : ℝ) ≤ ![0,0,1,1] i := by fin_cases i <;> norm_num
  have hu (i : Fin 4) : (![0,0,1,1] i : ℝ) ≤ 1 := by fin_cases i <;> norm_num
  simpa only [sub_zero, mul_one, sq_abs] using
    actual_gap_lower ![0,0,1,1] β 0 1 hl hu

/-- The unfiltered endpoint is admitted for every arbitrary real energy table. -/
example (E : Fin 4 → ℝ) :
    (1/36 : ℝ) ≤ physicalLocalPauliDllPlainPositiveGap 2 (hamiltonian E) (hermitian E) 0 := by
  simpa using actual_gap_floor E 0

/-- The four independent diagonal coefficients, including an interacting ZZ term. -/
example (c h₀ h₁ J β : ℝ) :
    FiniteCellPauliWordCertificate 2
      (hamiltonian ![c+h₀+h₁+J, c+h₀-h₁-J, c-h₀+h₁-J, c-h₀-h₁+J])
      (hermitian ![c+h₀+h₁+J, c+h₀-h₁-J, c-h₀+h₁-J, c-h₀-h₁+J]) β (Fin 2) :=
  certificate _ β


/-- The original physical Hamiltonian may be supplied directly, without an
external chosen-basis, word-certificate, kernel, or spectral-gap witness. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ) :
    FiniteCellPauliWordCertificate 2 H hH β (Fin 2) :=
  certificateOfDiagonal H hH hd β

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllPlainPositiveGap 2 H hH β :=
  diagonal_actual_gap_floor H hH hd β

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  diagonal_zero_iff H hH hd β X


example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {A : Type*} [Fintype A]
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β :=
  C.plain_gap_le_damped_gap hn hβ

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {A : Type*} [Fintype A]
    (C : FiniteCellPauliWordCertificate n H hH β A) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliDllPlainPositiveGap n H hH β) :=
  C.damped_form_gap hn hβ

example (E : Fin 4 → ℝ) {β : ℝ} (hβ : 0 < β) :
    Real.exp (-2*(|β| * energyWidth E) - (|β| * energyWidth E)^2/4)/36 ≤
      physicalLocalPauliDllDampedPositiveGap 2 (hamiltonian E) (hermitian E) β :=
  actual_damped_gap_floor E hβ

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag)
    {β : ℝ} (hβ : 0 < β) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllDampedPositiveGap 2 H hH β :=
  diagonal_actual_damped_gap_floor H hH hd hβ


example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) {A ι : Type*} [Fintype A] [Fintype ι]
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllNodeEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) weights times)
      (CFC.sqrt (hermGibbs H hH β))
      ((∑ i, weights i) * physicalLocalPauliDllPlainPositiveGap n H hH β) :=
  C.nodes_form_gap hn weights times hw

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) {A ι : Type*} [Fintype A] [Fintype ι]
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (hm : 0 < ∑ i, weights i) :
    (∑ i, weights i) * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllNodePositiveGap n H hH β weights times :=
  C.mass_mul_plain_gap_le_nodes_gap hn weights times hw hm

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) {A ι : Type*} [Fintype A] [Fintype ι]
    (C : FiniteCellPauliWordCertificate n H hH β A)
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (hm : ∑ i, weights i = 1) :
    physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllNodePositiveGap n H hH β weights times :=
  C.plain_gap_le_probability_nodes_gap hn weights times hw hm

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag)
    (β : ℝ) {ι : Type*} [Fintype ι]
    (weights times : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (hm : ∑ i, weights i = 1) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllNodePositiveGap 2 H hH β weights times :=
  diagonal_actual_probability_nodes_gap_floor H hH hd β weights times hw hm

/-- One arbitrary real time already inherits the constructive diagonal floor. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) (hH : H.IsHermitian) (hd : H.IsDiag)
    (β t : ℝ) :
    Real.exp (-2*(|β| * energyWidth (inputEnergies H)) -
      (|β| * energyWidth (inputEnergies H))^2/4)/36 ≤
      physicalLocalPauliDllNodePositiveGap 2 H hH β
        (fun _ : Unit => 1) (fun _ => t) := by
  exact diagonal_actual_probability_nodes_gap_floor H hH hd β _ _
    (fun _ => zero_le_one) (by simp)

#print axioms FiniteCellPauliWordCertificate.mass_mul_plain_gap_le_nodes_gap
#print axioms DiagonalCell.diagonal_actual_probability_nodes_gap_floor

#print axioms FiniteCellPauliWordCertificate.plain_gap_le_damped_gap
#print axioms DiagonalCell.certificate
#print axioms DiagonalCell.certificate_coefficient_width
#print axioms DiagonalCell.actual_gap_floor
#print axioms DiagonalCell.zero_iff
#print axioms DiagonalCell.actual_form_gap

end
end QuantumAlgorithmResearchTests.GibbsDiagonalCellWordRegression
