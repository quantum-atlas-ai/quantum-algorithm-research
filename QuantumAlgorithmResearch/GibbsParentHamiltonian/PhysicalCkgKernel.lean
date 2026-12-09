module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CkgSourceKernel
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The complete physical CKG plain source has the unique Gibbs zero-energy line

All n-site local Pauli proposals, their original normalization, the actual
Hermitian Hamiltonian's spectral components, and the same `hermGibbs` state
are retained. No high-temperature, locality, frequency-distinctness, or
filtered-commutant assumption is needed. The conclusion is a literal
zero-energy characterization of the complete physical source form.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

/-- Every complex multiple of the same Gibbs square root has zero source energy. -/
theorem ckgSourcePlainForm_smul_sqrt_eq_zero {ι : Type*} [Fintype ι]
    {ρ : Operator D} (hρ : ρ.PosDef) (β : ℝ) (ν : ι → ℝ)
    (A : ι → Operator D) (c : ℂ) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β ρ ν A (c • CFC.sqrt ρ) = 0 := by
  have hF (a : ι) : parentFactor ρ (A a) (c • CFC.sqrt ρ) = 0 := by
    rw [map_smul, parentFactor_sqrt hρ, smul_zero]
  simp only [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, hF, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left,
    mul_zero, Finset.sum_const_zero]

section CompleteProposalFamilies

variable {P : Type*} [Fintype P]

theorem physicalCkgPlainEnergy_nonneg (H : Operator D) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (A : P → Operator D) (X : Operator D) :
    0 ≤ physicalCkgPlainEnergy H hH β A X := by
  unfold physicalCkgPlainEnergy
  exact Finset.sum_nonneg fun p _ => ckgSourcePlainForm_re_nonneg hβ
    (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
    (hermPhysicalBohrFamily H hH (A p)) X

/-- Zero complete CKG source energy recovers every original, unfiltered proposal factor. -/
theorem physicalCkgPlainEnergy_zero_implies_parentFactors
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D)
    (hzero : physicalCkgPlainEnergy H hH β A X = 0) :
    ∀ p, parentFactor (hermGibbs H hH β) (A p) X = 0 := by
  unfold physicalCkgPlainEnergy at hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p (_ : p ∈ (Finset.univ : Finset P)) =>
      ckgSourcePlainForm_re_nonneg hβ (hermGibbs H hH β)
        (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X)).mp hzero
  intro p
  have hp := ckgSourcePlainForm_parentFactor_sum_eq_zero hβ (hermGibbs H hH β)
    (hermPhysicalBohrFrequencies H hH) (hermPhysicalBohrFamily H hH (A p)) X
    (hterm p (Finset.mem_univ p))
  simpa only [sum_hermPhysicalBohrFamily] using hp

theorem physicalCkgPlainEnergy_smul_gibbsRoot (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (c : ℂ) :
    physicalCkgPlainEnergy H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalCkgPlainEnergy
  simp only [ckgSourcePlainForm_smul_sqrt_eq_zero (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β),
    Complex.zero_re, Finset.sum_const_zero]

end CompleteProposalFamilies

/-- The exact zero-energy line of the original complete normalized local-Pauli CKG source.
Repeated eigenvalues and repeated Bohr frequencies are allowed. -/
theorem physicalLocalPauliCkgPlainEnergy_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    let ρ := hermGibbs H hH β
    have hρ : ρ.PosDef := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β
    let Y := thermalUnSandwich ρ X
    have hF := physicalCkgPlainEnergy_zero_implies_parentFactors H hH hβ
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X hzero
    have hcomm : ∀ p : Fin n × Fin 3,
        Y * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p = Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * Y := by
      intro p
      exact ((parentFactor_eq_zero_iff hρ).mp (hF p)).symm
    obtain ⟨c, hc⟩ := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Y hcomm
    refine ⟨c, ?_⟩
    calc
      X = thermalSandwich ρ Y := (thermalSandwich_thermalUnSandwich hρ X).symm
      _ = thermalSandwich ρ (c • (1 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))) := by rw [hc]
      _ = c • CFC.sqrt ρ := by
        unfold thermalSandwich
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, fourthRoot_mul_self]
  · rintro ⟨c, rfl⟩
    exact physicalCkgPlainEnergy_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

/-- Every vector outside the Gibbs line has strictly positive CKG plain source energy.
This is a pointwise assertion, not a uniform quantitative spectral-gap estimate. -/
theorem physicalLocalPauliCkgPlainEnergy_pos_off_gibbs {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hne : physicalCkgPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≠ 0 := by
    intro hzero
    exact hX ((physicalLocalPauliCkgPlainEnergy_eq_zero_iff hn H hH hβ X).mp hzero)
  exact lt_of_le_of_ne (physicalCkgPlainEnergy_nonneg H hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) (Ne.symm hne)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
