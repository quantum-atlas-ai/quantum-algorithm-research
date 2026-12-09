import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteTimeDllKernel
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-!
# Literal consumers of the finite DLL frequency-observability construction

The final consumers have no left-inverse, rank, kernel, commutativity,
high-temperature, or spectral-gap assumption. Every original proposal and
complete Bohr label is retained. Scalar reconstruction includes empty and
one-frequency labels; explicit aliasing is a negative control, not a
counterexample for the complete physical Pauli source. The physical rule
has probability weights (half mass is already in the plain source).
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

example (ν τ : ℝ) (j : ℕ) :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν ((j : ℝ) * τ) = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ν τ ^ j :=
  bohrPhase_nat_time ν τ j

example {α : Type*} [Fintype α] [DecidableEq α]
    (ν : α → ℝ) (τ : ℝ)
    (h : Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) τ)) :
    ∃ R : α → Fin (Fintype.card α) → ℂ, ∀ a b,
      ∑ i, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν b) ((i : ℝ) * τ) = if a = b then 1 else 0 :=
  finiteFourierRecovery ν τ h

example {α : Type*} [Fintype α] (ν : α → ℝ) (hν : Function.Injective ν) :
    0 < Real.pi / ((∑ a, |ν a|) + 1) ∧
      Function.Injective (fun a => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (ν a) (Real.pi / ((∑ a, |ν a|) + 1))) :=
  bohrPhase_injective_sum_abs ν hν

example : ∃ R : Fin 0 → Fin 0 → ℂ, ∀ a b,
    ∑ i : Fin 0, R a i * Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (0 : ℝ) ((i : ℝ) * 1) = if a = b then 1 else 0 := by
  apply finiteFourierRecovery_fin (fun _ => 0) 1
  intro a
  exact Fin.elim0 a

example : Function.Injective (fun _ : Fin 1 => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 Real.pi) := by
  intro a b _
  exact Subsingleton.elim a b

example : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 0 = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 1 0 := by simp [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]

/-- A positive time step can alias distinct labels; this cannot be omitted
from an arbitrary-grid theorem. The explicit constructed step avoids it. -/
theorem fdnr_positive_step_alias : Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 1 = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (2 * Real.pi) 1 := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_two_pi_mul_I.symm

theorem fdnr_aliased_sum_hides_components :
    Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase 0 1 * (1 : ℂ) + Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (2 * Real.pi) 1 * (-1 : ℂ) = 0 ∧
      (1 : ℂ) ≠ 0 := by
  rw [← fdnr_positive_step_alias]
  constructor
  · ring
  · norm_num

example {D : ℕ} {ι : Type*} [Fintype ι] (β : ℝ)
    (ρ : Operator D) (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (dllGaussianPlainForm β ρ ν A X).re = 0 ↔
      parentFactor ρ (∑ a, (dllGaussianFilter β (ν a) : ℂ) • A a) X = 0 :=
  dllGaussianPlainForm_re_eq_zero_iff_filteredParent β ρ ν A X

example {D : ℕ} {ι : Type*} [Fintype ι] (β t : ℝ) (ν : ι → ℝ)
    (ρ : Operator D) (A : ι → Operator D) (X : Operator D) :
    parentFactor ρ
      (filteredBohrSum (dllGaussianFilter β) ν (bohrPhasedFamily ν t A)) X =
    ∑ v : ckgFrequencyType ν, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (v : ℝ) t •
      ((dllGaussianFilter β (v : ℝ) : ℂ) • parentFactor ρ (ckgFrequencyGroup ν A v) X) :=
  parentFactor_filteredBohrPhased_eq_phaseSmul β ν t ρ A X

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) :
    Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) ≤ D * D :=
  physicalDllFrequency_card_le H hH

example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian) :
    (∑ _ : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))),
      1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ)) = 1 :=
  physicalDllUniformGridWeights_mass H hH

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ X

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDllUniformGridEnergy_pos_off_gibbs hn H hH hβ X hX

/-- A literal source sum, not a renamed surrogate energy. -/
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ i : Fin (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH))),
      (1 / (Fintype.card (ckgFrequencyType (hermPhysicalBohrFrequencies H hH)) : ℝ)) *
      ∑ p : Fin n × Fin 3,
        (dllGaussianPlainForm β (hermGibbs H hH β) (hermPhysicalBohrFrequencies H hH)
          (bohrPhasedFamily (hermPhysicalBohrFrequencies H hH)
            ((i : ℝ) * dllFrequencyStep (hermPhysicalBohrFrequencies H hH))
            (hermPhysicalBohrFamily H hH (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))) X).re) = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllUniformGridEnergy (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt
        (hermGibbs (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY_isHermitian 1 0) β) :=
  physicalLocalPauliDllUniformGridEnergy_eq_zero_iff (by norm_num) _ _ hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllUniformGridEnergy 0 (Matrix.isHermitian_zero) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs 0 (Matrix.isHermitian_zero) β) :=
  physicalLocalPauliDllUniformGridEnergy_eq_zero_iff (by norm_num) _ _ hβ X

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
      ((1 + Complex.I) • CFC.sqrt (hermGibbs H hH β)) = 0 :=
  (physicalLocalPauliDllUniformGridEnergy_eq_zero_iff hn H hH hβ _).mpr ⟨_, rfl⟩

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllUniformGridEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  simp [physicalDllUniformGridEnergy, physicalDllNodeEnergy, physicalDllTimePlainEnergy]

/-- Coherent collision at a repeated frequency is preserved at every time. -/
example {β : ℝ} (hβ : 0 < β) (B X : Operator 2) (t : ℝ) :
    (dllGaussianPlainForm β (1 : Operator 2) (fun _ : Fin 2 => 0)
      (bohrPhasedFamily (fun _ : Fin 2 => 0) t (fun i => if i = 0 then B else -B)) X).re = 0 := by
  apply dllGaussianPlainForm_phased_re_eq_zero_of_ckgSourcePlainForm hβ
  apply (ckgSourcePlainForm_eq_zero_iff_frequencyGroups hβ (1 : Operator 2)
    (fun _ : Fin 2 => 0) (fun i => if i = 0 then B else -B) X).mpr
  intro v
  have hgrp : ckgFrequencyGroup (fun _ : Fin 2 => 0)
      (fun i => if i = 0 then B else -B) v = 0 := by
    unfold ckgFrequencyGroup
    rw [Fin.sum_univ_two]
    split_ifs <;> simp
  rw [hgrp, Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_zero]

#print axioms finiteFourierRecovery_fin
#print axioms finiteFourierRecovery
#print axioms finiteRecovery_smul_sum
#print axioms finiteFourier_sum_eq_zero_iff
#print axioms bohrPhase_injective_of_abs_le
#print axioms bohrPhase_injective_sum_abs
#print axioms dllGaussianPhasedNode_re_eq_zero_iff_ckgSourcePlainForm
#print axioms physicalDllNodeEnergy_eq_zero_iff_physicalCkgPlainEnergy_eq_zero
#print axioms physicalLocalPauliDllNodeEnergy_eq_zero_iff
#print axioms dllFrequencyStep_nonalias
#print axioms physicalDllFrequency_card_le
#print axioms physicalDllUniformGridWeights_mass
#print axioms physicalLocalPauliDllGridEnergy_eq_zero_iff
#print axioms physicalLocalPauliDllUniformGridEnergy_eq_zero_iff
#print axioms physicalLocalPauliDllUniformGridEnergy_pos_off_gibbs
#print axioms fdnr_positive_step_alias
#print axioms fdnr_aliased_sum_hides_components
