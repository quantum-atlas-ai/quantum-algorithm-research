module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllParent
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# Actual DLL parent kernels in the commuting-conjugate model

The positive original sech density and continuity recover the plain source
at time zero from a zero damped energy. This implication holds for arbitrary
finite sources, but its converse is not asserted there: plain cancellations
need not persist at other times. For the complete physical Pauli family, the
existing commuting plain-kernel theorem then identifies both actual parent
kernels with the same Gibbs square-root line.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- A zero positive sech average forces the Gaussian plain form at time zero to vanish. -/
theorem dllGaussianPlainForm_eq_zero_of_damped_eq_zero {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 < β) (ρ : Operator D) (ν : ι → ℝ)
    (A : ι → Operator D) (X : Operator D)
    (hzero : (dllGaussianDampedForm β ρ ν A X).re = 0) :
    (dllGaussianPlainForm β ρ ν A X).re = 0 := by
  let f : ℝ → ℝ := fun t => (2 * sechTimeDensity β t) *
    (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re
  have hc : Continuous f :=
    (continuous_const.mul (sechTimeDensity_continuous hβ)).mul
      (Complex.continuous_re.comp (continuous_wplainForm_bohrPhased
        (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X))
  have hnn : 0 ≤ f := fun t => mul_nonneg
    (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    (dllGaussianPlainForm_re_nonneg β ρ ν (bohrPhasedFamily ν t A) X)
  have hi : Integrable f := by
    have h := (wplainForm_sechPhased_integrable hβ
      (fun a b => dllGaussianFilter β (ν a) * dllGaussianFilter β (ν b)) ρ ν A X).re
    change Integrable (fun t : ℝ =>
      (((2 * sechTimeDensity β t : ℝ) : ℂ) *
        dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν t A) X).re) at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  have hzint : ∫ t : ℝ, f t = 0 :=
    (dllGaussianDampedForm_re_eq_sechAverage hβ ρ ν A X).symm.trans hzero
  have hz := Qatlib.Concepts.GibbsSource.CkgBounds.continuous_nonneg_integral_eq_zero hc hnn hi hzint
  have ht := congrFun hz 0
  dsimp only [f] at ht
  have hd : 2 * sechTimeDensity β 0 ≠ 0 :=
    ne_of_gt (mul_pos two_pos (sechTimeDensity_pos hβ 0))
  have hp := (mul_eq_zero.mp ht).resolve_left hd
  simpa only [bohrPhasedFamily_at_zero] using hp

/-- Every original proposal is retained in the damped-to-plain implication. -/
theorem physicalDllPlainEnergy_eq_zero_of_damped_eq_zero {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D)
    (hzero : physicalDllDampedEnergy H hH β A X = 0) :
    physicalDllPlainEnergy H hH β A X = 0 := by
  unfold physicalDllDampedEnergy at hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      dllGaussianDampedForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)).mp hzero
  unfold physicalDllPlainEnergy
  apply Finset.sum_eq_zero
  intro p hp
  exact dllGaussianPlainForm_eq_zero_of_damped_eq_zero hβ
    (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X (hterm p hp)

theorem physicalLocalPauliDllDampedEnergy_eq_zero_iff_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    exact (physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting
      hn H hH β hcomm X).mp
      (physicalDllPlainEnergy_eq_zero_of_damped_eq_zero
        H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X hzero)
  · rintro ⟨c, rfl⟩
    rw [physicalDllDampedEnergy_eq_parentOp, physicalDllDampedParentOp_smul_gibbsRoot]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

theorem physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting hn H hH β hcomm X).mp
    rw [physicalDllPlainEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalDllPlainParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

theorem physicalLocalPauliDllDampedParentOp_eq_zero_iff_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    apply (physicalLocalPauliDllDampedEnergy_eq_zero_iff_of_commuting hn H hH hβ hcomm X).mp
    rw [physicalDllDampedEnergy_eq_parentOp, hzero]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  · rintro ⟨c, rfl⟩
    exact physicalDllDampedParentOp_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

theorem physicalLocalPauliDllPlainParentOp_ker_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliDllPlainParentOp_eq_zero_iff_of_commuting hn H hH β hcomm X,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

theorem physicalLocalPauliDllDampedParentOp_ker_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      Submodule.span ℂ {CFC.sqrt (hermGibbs H hH β)} := by
  ext X
  rw [LinearMap.mem_ker,
    physicalLocalPauliDllDampedParentOp_eq_zero_iff_of_commuting hn H hH hβ hcomm X,
    Submodule.mem_span_singleton]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c, hc.symm⟩

theorem physicalLocalPauliDllDampedParentOp_ker_eq_plain_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :
    LinearMap.ker (physicalDllDampedParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) =
      LinearMap.ker (physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) := by
  rw [physicalLocalPauliDllDampedParentOp_ker_of_commuting hn H hH hβ hcomm,
    physicalLocalPauliDllPlainParentOp_ker_of_commuting hn H hH β hcomm]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
