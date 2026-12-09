module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliWordSupport
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingIncidentSum
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliCoercivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# Complete physical Pauli Hamiltonian incidence

Every interaction is the actual CSS-encoded Pauli word.  The original local
X,Y,Z proposals determine its sign-changing terms and the exact incidence
count; these are not data fields or external matrix-sign assumptions.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

def pauliAffectedTerms (a b : ι → PauliBits n) (p : Fin n × Fin 3) : Finset ι :=
  Finset.univ.filter fun j => pauliWordAffected (a j) (b j) p

def pauliIncidentTerms (a b : ι → PauliBits n) (i : Fin n) : Finset ι :=
  Finset.univ.filter fun j => i ∈ pauliWordSupport (a j) (b j)

noncomputable def pauliLocalStrength (a b : ι → PauliBits n) (J : ι → ℝ)
    (i : Fin n) : ℝ :=
  ∑ j ∈ pauliIncidentTerms a b i, |J j|

noncomputable def pauliInteractionSum (a b : ι → PauliBits n) (J : ι → ℝ) :
    Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  ∑ j, (J j : ℂ) • physicalPauliWord n (a j) (b j)

theorem pauliAffectedTerms_subset_incident (a b : ι → PauliBits n)
    (p : Fin n × Fin 3) :
    pauliAffectedTerms a b p ⊆ pauliIncidentTerms a b p.1 := by
  intro j hj
  simp only [pauliAffectedTerms, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp only [pauliIncidentTerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact pauliWordAffected_support (a j) (b j) p hj

/-- A proposal only pays its site's local coefficient strength. -/
theorem pauliAffectedTerms_strength_le (a b : ι → PauliBits n) (J : ι → ℝ)
    (p : Fin n × Fin 3) :
    (∑ j ∈ pauliAffectedTerms a b p, |J j|) ≤ pauliLocalStrength a b J p.1 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (pauliAffectedTerms_subset_incident a b p)
  intro j _ _
  exact abs_nonneg (J j)

/-- The exact full three-axis weighted incidence formula. -/
theorem sum_pauliAffectedTerms_weights (a b : ι → PauliBits n) (w : ι → ℝ) :
    (∑ p : Fin n × Fin 3, ∑ j ∈ pauliAffectedTerms a b p, w j) =
      ∑ j, 2 * (pauliWordSupport (a j) (b j)).card * w j := by
  simp only [pauliAffectedTerms, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact sum_pauliWordAffected_weight (a j) (b j) (w j)

/-- k-locality gives the complete 2k counting coefficient, without a degree bound. -/
theorem sum_pauliAffectedTerms_weights_le (a b : ι → PauliBits n) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (k : ℕ)
    (hk : ∀ j, (pauliWordSupport (a j) (b j)).card ≤ k) :
    (∑ p : Fin n × Fin 3, ∑ j ∈ pauliAffectedTerms a b p, w j) ≤
      2 * (k : ℝ) * ∑ j, w j := by
  rw [sum_pauliAffectedTerms_weights, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (hw j)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk j)) (by norm_num)

/-- Reversing the exact support incidence pays the local strength once. -/
theorem sum_pauliSupport_weights (a b : ι → PauliBits n) (J : ι → ℝ)
    (d : Fin n → ℝ) :
    (∑ j, |J j| * ∑ i ∈ pauliWordSupport (a j) (b j), d i) =
      ∑ i, pauliLocalStrength a b J i * d i := by
  simp only [pauliWordSupport, pauliLocalStrength, pauliIncidentTerms,
    Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a j i ≠ 0 ∨ b j i ≠ 0 <;> simp [h]

/-- No degree or total interaction count occurs after the support sum is reversed. -/
theorem sum_pauliSupport_weights_le (a b : ι → PauliBits n) (J : ι → ℝ)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (K : ℝ)
    (hK : ∀ i, pauliLocalStrength a b J i ≤ K) :
    (∑ j, |J j| * ∑ i ∈ pauliWordSupport (a j) (b j), d i) ≤
      K * ∑ i, d i := by
  rw [sum_pauliSupport_weights, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hK i) (hd i)

private theorem weighted_pauli_conjugation [DecidableEq ι] (a b : ι → PauliBits n) (J : ι → ℝ)
    (p : Fin n × Fin 3) (j : ι) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * ((J j : ℂ) • physicalPauliWord n (a j) (b j)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if j ∈ pauliAffectedTerms a b p then
        -((J j : ℂ) • physicalPauliWord n (a j) (b j))
      else (J j : ℂ) • physicalPauliWord n (a j) (b j) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul,
    localPauliMatrix_conjugate_physicalPauliWord, pauliAffectedTerms,
    Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

/-- The actual incident Hamiltonian is exactly the affected interaction sum. -/
theorem incidentHamiltonian_pauliInteractionSum (a b : ι → PauliBits n) (J : ι → ℝ)
    (p : Fin n × Fin 3) :
    incidentHamiltonian (pauliInteractionSum a b J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) =
      ∑ j ∈ pauliAffectedTerms a b p, (J j : ℂ) • physicalPauliWord n (a j) (b j) := by
  classical
  exact incidentHamiltonian_sum_of_conjugation_signs _ _ _
    (weighted_pauli_conjugation a b J p)

/-- A local coefficient bound produces every original proposal's actual operator-norm bound. -/
theorem norm_incidentHamiltonian_pauliInteractionSum_le
    (a b : ι → PauliBits n) (J : ι → ℝ) (K : ℝ)
    (hK : ∀ i, pauliLocalStrength a b J i ≤ K) (p : Fin n × Fin 3) :
    ‖incidentHamiltonian (pauliInteractionSum a b J) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K := by
  rw [incidentHamiltonian_pauliInteractionSum]
  calc
    _ ≤ ∑ j ∈ pauliAffectedTerms a b p,
        ‖(J j : ℂ) • physicalPauliWord n (a j) (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ pauliAffectedTerms a b p, |J j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (norm_physicalPauliWord_le_one n (a j) (b j)) (abs_nonneg (J j))
    _ ≤ pauliLocalStrength a b J p.1 := pauliAffectedTerms_strength_le a b J p
    _ ≤ K := hK p.1

/-- Pairwise commuting actual words discharge the full proposal-conjugate commutation premise. -/
theorem commute_pauliInteractionSum_conjugate
    (a b : ι → PauliBits n) (J : ι → ℝ)
    (hpair : ∀ j k, Commute (physicalPauliWord n (a j) (b j))
      (physicalPauliWord n (a k) (b k))) (p : Fin n × Fin 3) :
    Commute (pauliInteractionSum a b J)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliInteractionSum a b J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) := by
  classical
  apply commute_sum_conjugate_of_pairwise_conjugation_signs
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) (fun j => (J j : ℂ) • physicalPauliWord n (a j) (b j))
    (pauliAffectedTerms a b p)
  · intro j k
    change ((J j : ℂ) • physicalPauliWord n (a j) (b j)) *
        ((J k : ℂ) • physicalPauliWord n (a k) (b k)) = _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [(hpair j k).eq]
    congr 1
    ring
  · exact weighted_pauli_conjugation a b J p

/-- Complete physical plain-DLL coercivity now consumes local strength rather than abstract signs. -/
theorem physicalDllPlainEnergy_ge_bareGradient_pauliInteractionSum
    (hn : 0 < n) (a b : ι → PauliBits n) (J : ι → ℝ)
    (hH : (pauliInteractionSum a b J).IsHermitian) (β K : ℝ)
    (hpair : ∀ j k, Commute (physicalPauliWord n (a j) (b j))
      (physicalPauliWord n (a k) (b k)))
    (hK : ∀ i, pauliLocalStrength a b J i ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) * (∑ p : Fin n × Fin 3,
      (kmsInner (hermGibbs (pauliInteractionSum a b J) hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
      incidentGaussianRecoveryConstant β K ^ 2 *
        physicalDllPlainEnergy (pauliInteractionSum a b J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs (pauliInteractionSum a b J) hH β) Y) := by
  exact physicalDllPlainEnergy_ge_bareGradient hn (pauliInteractionSum a b J) hH β K
    (commute_pauliInteractionSum_conjugate a b J hpair)
    (norm_incidentHamiltonian_pauliInteractionSum_le a b J K hK) Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian
