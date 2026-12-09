import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.DllDampedKernelGeneral
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceGapCoercivity
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-!
The general damped-kernel/spectrum declarations are imported from the
canonical parallel implementation `GeneralDllDampedSpectrum`; this module retains
its distinct transport and comparison consumers. Both source histories are
preserved in the unified research branch.

# Unconditional damped DLL positive gaps and a comparison consumer

The commuting-conjugate hypothesis is removed from the actual damped DLL
spectral chain. For every positive site number, arbitrary Hermitian
Hamiltonian and positive inverse temperature, the exact unconditional
damped kernel proves the parent nonzero, hence the existing genuine minimum
positive spectrum `physicalLocalPauliDllDampedPositiveGap` is nonempty,
strictly positive, attained and supplies the full source form gap. No
commutativity, high-temperature, locality or gap assumption is used.

A generic quantitative consumer follows: any complete all-input energy
comparison `damped ≤ c * plain` with `c > 0` identifies the plain parent
kernel with the same Gibbs square-root line (a zero plain energy forces a
zero damped energy by positivity, and the damped kernel applies), and
transports the actual damped gap to a lower bound on the actual plain gap:
`delta_damped / c ≤ delta_plain`. These `_of_comparison` statements remain
conditional quantitative interfaces; no model-level comparison or uniform
size-independent gap bound is claimed. At zero sites the inherited gap
value stays zero and is not claimed positive.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-! ## Unconditional damped spectral chain -/

/-- Any complete energy comparison identifies
the plain parent kernel with the Gibbs square-root line: a zero plain
energy forces a zero damped energy by the comparison and positivity, and
the exact unconditional damped kernel applies. The sign of the comparison
coefficient is irrelevant for this zero-equivalence. -/
theorem physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ d : ℂ, X = d • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    have hplain : physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 := by
      rw [physicalDllPlainEnergy_eq_parentOp, hzero]
      simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    have hdamp : physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 :=
      le_antisymm (by have hle := hcmp X; rw [hplain] at hle; simpa using hle)
        (physicalDllDampedEnergy_nonneg H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    exact (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn H hH hβ X).mp hdamp
  · rintro ⟨d, rfl⟩
    exact physicalDllPlainParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) d

/-- Under a complete energy comparison the plain parent kernel is the Gibbs
square-root line. -/
theorem physicalLocalPauliDllPlainParentOp_ker_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_comparison
      hn H hH hβ hcmp X,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨d, hd⟩ <;> exact ⟨d, hd.symm⟩

/-- Under a complete energy comparison the plain parent is nonzero, hence
its genuine positive spectrum is nonempty. -/
theorem physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))).Nonempty :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero _
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) _
      (CFC.sqrt (hermGibbs H hH β))
      (fun X hX => (physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_comparison
        hn H hH hβ hcmp X).mp hX))

/-- Under a complete energy comparison the existing actual minimum positive
plain spectrum is strictly positive. -/
theorem physicalLocalPauliDllPlainPositiveGap_pos_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    0 < physicalLocalPauliDllPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_pos _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_comparison
      hn H hH hβ hcmp)

/-- Under a complete energy comparison the existing actual minimum positive
plain spectrum is attained at a strictly positive eigenvalue. -/
theorem physicalLocalPauliDllPlainPositiveGap_attained_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    ∃ i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) × Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      0 < Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i ∧
      Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenvalues (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) i =
          physicalLocalPauliDllPlainPositiveGap n H hH β :=
  Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_attained _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_comparison
      hn H hH hβ hcmp)

/-- Under a complete energy comparison the existing actual minimum positive
plain spectrum is coercive for the complete plain energy form. -/
theorem physicalLocalPauliDllPlainPositiveGap_formGap_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (physicalLocalPauliDllPlainPositiveGap n H hH β) := by
  have h := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveGap_formGap
    (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (CFC.sqrt (hermGibbs H hH β))
    (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    (fun X hX => (physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_comparison
      hn H hH hβ hcmp X).mp hX)
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact h X

/-- Any complete energy comparison with a positive coefficient transports
the actual damped minimum positive gap to the actual plain one, with no
commutativity or separately assumed gap hypothesis. The damped form-gap is
derived internally from the complete unconditional damped spectrum. -/
theorem physicalLocalPauliDllPositiveGap_le_of_comparison
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    {c : ℝ} (hc : 0 < c)
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β / c ≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hgap := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer hc hcmp
    (physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ)
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
    (physicalLocalPauliDllPlain_positiveSpectrum_nonempty_of_comparison
      hn H hH hβ hcmp)
    (physicalLocalPauliDllDampedPositiveGap n H hH β / c)
  intro i hi
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
    (physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllPlainEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ (physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
    _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i

/-- A complete upper comparison automatically has a positive coefficient,
because the actual damped parent has a genuine positive-energy eigenoperator. -/
theorem physicalLocalPauliDll_comparison_coefficient_pos
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) : 0 < c := by
  let L := physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let hL := physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  obtain ⟨i, hi, _⟩ := physicalLocalPauliDllDampedPositiveGap_attained hn H hH hβ
  let X := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i
  have hnorm : 0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i)
  have henergy : 0 < physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalDllDampedEnergy_eq_parentOp]
    change 0 < (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re
    rw [Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, Qatlib.Concepts.GibbsSource.FormAlgebra.ofReal_mul_re]
    exact mul_pos hi hnorm
  have hplain := physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  by_contra hc
  have hc0 : c ≤ 0 := le_of_not_gt hc
  have hnonpos : c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc0 hplain
  exact (not_lt_of_ge ((hcmp X).trans hnonpos)) henergy

/-- Actual full DLL gap transfer with no extra sign, commutation or form-gap
premise beyond the original complete energy comparison. -/
theorem physicalLocalPauliDllPositiveGap_comparison_general
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (hcmp : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      c * physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hc := physicalLocalPauliDll_comparison_coefficient_pos hn H hH hβ hcmp
  have h := physicalLocalPauliDllPositiveGap_le_of_comparison hn H hH hβ hc hcmp
  exact (div_le_iff₀ hc).mp h |>.trans_eq (mul_comm _ _)

/-- A complete two-sided comparison transfers the lower factor too. The
upper comparison supplies the plain Gibbs kernel internally. The lower
factor is allowed to be negative, in which case the conclusion is vacuous. -/
theorem physicalLocalPauliDllPositiveGap_lower_of_two_comparisons
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) {c a : ℝ}
    (hupper : ∀ X, physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      c * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (hlower : ∀ X, a * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :
    a * physicalLocalPauliDllPlainPositiveGap n H hH β ≤
      physicalLocalPauliDllDampedPositiveGap n H hH β := by
  by_cases ha : 0 ≤ a
  · have hplain := physicalLocalPauliDllPlainPositiveGap_formGap_of_comparison hn H hH hβ hupper
    have hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
        (CFC.sqrt (hermGibbs H hH β))
        (a * physicalLocalPauliDllPlainPositiveGap n H hH β) := by
      intro X
      calc
        _ = a * (physicalLocalPauliDllPlainPositiveGap n H hH β *
            Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by ring
        _ ≤ a * physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
          mul_le_mul_of_nonneg_left (hplain X) ha
        _ ≤ _ := hlower X
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap _ _
      (physicalLocalPauliDllDamped_positiveSpectrum_nonempty hn H hH hβ)
    intro i hi
    apply Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap _
      (physicalDllDampedParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalDllDampedEnergy_eq_parentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ (physicalDllDampedParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      _ _ hgap (ne_of_gt hi) _ (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero _ _ i)
    exact Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply _ _ i
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha)
      (physicalLocalPauliDllPlainPositiveGap_pos_of_comparison hn H hH hβ hupper).le).trans
        (physicalLocalPauliDllDampedPositiveGap_pos hn H hH hβ).le

end QuantumAlgorithmResearch.GibbsParentHamiltonian
