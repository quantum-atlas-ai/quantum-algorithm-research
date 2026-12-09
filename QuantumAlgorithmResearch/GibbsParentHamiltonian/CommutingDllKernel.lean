module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliCoercivity
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
public import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates

@[expose] public section

/-!
# The complete commuting-DLL plain source has exactly the Gibbs zero-energy line

The source keeps every original normalized local Pauli proposal and every
Bohr component. The commutation condition is imposed on each actual
proposal conjugate of H. No shared incident bound, positive temperature,
distinct spectrum, or filtered-commutant premise is required for the
zero-energy characterization.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {I : Type*} [Fintype I]

theorem physicalDllPlainEnergy_nonneg (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : I → Operator D) (X : Operator D) :
    0 ≤ physicalDllPlainEnergy H hH β A X := by
  unfold physicalDllPlainEnergy
  apply Finset.sum_nonneg
  intro p _
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered]
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_nonneg
    (parentFactor (hermGibbs H hH β)
      (filteredBohrSum (dllGaussianFilter β) (hermPhysicalBohrFrequencies H hH)
        (hermPhysicalBohrFamily H hH (A p))) X)
  rw [Complex.mul_re, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_re]
  norm_num
  linarith

/-- The Gibbs line vanishes for every physical DLL proposal family. -/
theorem physicalDllPlainEnergy_smul_gibbsRoot
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : I → Operator D) (c : ℂ) :
    physicalDllPlainEnergy H hH β A (c • CFC.sqrt (hermGibbs H hH β)) = 0 := by
  unfold physicalDllPlainEnergy
  apply Finset.sum_eq_zero
  intro p _
  rw [dllGaussianPlainForm, wplainForm_rankOne_eq_filtered, map_smul,
    parentFactor_sqrt (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β), smul_zero]
  simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Exact Gibbs zero-energy characterization of the original complete commuting-DLL source. -/
theorem physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) := by
  constructor
  · intro hzero
    let ρ := hermGibbs H hH β
    have hρ : ρ.PosDef := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β
    obtain ⟨Y, rfl⟩ := thermalSandwich_surjective hρ X
    rw [physicalDllPlainEnergy_eq_filteredGradient hn] at hzero
    have hscale : (1 / (6 * (n : ℝ))) ≠ 0 := by positivity
    have hgrad : physicalPauliFilteredGradient n H hH β Y = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hscale
    unfold physicalPauliFilteredGradient at hgrad
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p (_ : p ∈ (Finset.univ : Finset (Fin n × Fin 3))) =>
        kmsInner_re_self_nonneg ρ
          (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).mp hgrad
    have hbare : ∀ p : Fin n × Fin 3,
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y = Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p := by
      intro p
      have hQ : kmsNorm ρ
          (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) = 0 := by
        unfold kmsNorm
        rw [hterm p (Finset.mem_univ p), Real.sqrt_zero]
      have hP := kmsNorm_localPauli_commutator_le_physicalFilteredProposal
        n H hH β p (hcomm p) ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ (le_refl _) Y
      change kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤ _ at hP
      rw [hQ, mul_zero] at hP
      have hz : kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) = 0 :=
        le_antisymm hP (Real.sqrt_nonneg _)
      exact sub_eq_zero.mp ((kmsNorm_eq_zero_iff hρ _).mp hz)
    have hnorm : ∀ p : Fin n × Fin 3,
        Y * Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p = Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p * Y := by
      intro p
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, Matrix.mul_smul, Matrix.smul_mul, hbare p]
    obtain ⟨c, hc⟩ := Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli_commutant_scalar hn Y hnorm
    refine ⟨c, ?_⟩
    rw [hc]
    unfold thermalSandwich
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, fourthRoot_mul_self]
  · rintro ⟨c, rfl⟩
    exact physicalDllPlainEnergy_smul_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) c

/-- Strict positivity off the Gibbs line is pointwise, without a uniform gap assertion. -/
theorem physicalLocalPauliDllPlainEnergy_pos_off_gibbs_of_commuting
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hne : physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≠ 0 := by
    intro hz
    exact hX ((physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting
      hn H hH β hcomm X).mp hz)
  exact lt_of_le_of_ne (physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    (Ne.symm hne)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
