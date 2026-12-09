module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingModularBound
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily

@[expose] public section

/-!
# Incident-strength bounds for finite commuting Hamiltonian sums

A term's sign under conjugation by a proposal determines whether it contributes
to (H - P H P)/2. Unaffected terms cancel exactly. Pairwise commuting terms
then discharge the commutation premise of the imaginary-time multiplier
theorem. The norm bound uses only the sum of norms of the sign-changing terms.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Only sign-changing terms survive the exact incident-Hamiltonian projection. -/
theorem incidentHamiltonian_sum_of_conjugation_signs
    (P : Operator D) (B : ι → Operator D) (S : Finset ι)
    (hflip : ∀ i, P * B i * P = if i ∈ S then -(B i) else B i) :
    incidentHamiltonian (∑ i, B i) P = ∑ i ∈ S, B i := by
  have hconj : P * (∑ i, B i) * P =
      ∑ i, if i ∈ S then -(B i) else B i := by
    simp only [Matrix.mul_sum, Finset.sum_mul, hflip]
  rw [incidentHamiltonian, hconj, ← Finset.sum_sub_distrib, Finset.smul_sum]
  calc
    _ = ∑ i : ι, if i ∈ S then B i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp only [if_pos hi, sub_neg_eq_add, ← two_smul ℂ (B i), smul_smul]
        norm_num
      · simp only [if_neg hi, sub_self, smul_zero]
    _ = ∑ i ∈ S, if i ∈ S then B i else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp only [if_neg hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [if_pos hi]

/-- A commuting interaction family makes H commute with its proposal conjugate. -/
theorem commute_sum_conjugate_of_pairwise_conjugation_signs
    (P : Operator D) (B : ι → Operator D) (S : Finset ι)
    (hpair : ∀ i j, Commute (B i) (B j))
    (hflip : ∀ i, P * B i * P = if i ∈ S then -(B i) else B i) :
    Commute (∑ i, B i) (P * (∑ i, B i) * P) := by
  have hconj : P * (∑ i, B i) * P =
      ∑ i, if i ∈ S then -(B i) else B i := by
    simp only [Matrix.mul_sum, Finset.sum_mul, hflip]
  change (∑ i, B i) * (P * (∑ i, B i) * P) =
    (P * (∑ i, B i) * P) * (∑ i, B i)
  rw [hconj]
  simp only [Matrix.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ S
  · simpa only [if_pos hi, mul_neg, neg_mul] using congrArg Neg.neg (hpair j i).eq
  · simpa only [if_neg hi] using (hpair j i).eq

/-- The incident bound involves the affected interaction norms alone. -/
theorem norm_incidentHamiltonian_sum_le
    (P : Operator D) (B : ι → Operator D) (S : Finset ι)
    (hflip : ∀ i, P * B i * P = if i ∈ S then -(B i) else B i) :
    ‖incidentHamiltonian (∑ i, B i) P‖ ≤ ∑ i ∈ S, ‖B i‖ := by
  rw [incidentHamiltonian_sum_of_conjugation_signs P B S hflip]
  exact norm_sum_le S B

/-- The original physical local Pauli source consumes a finite incident-strength bound. -/
theorem kmsNorm_localPauli_commutator_le_commuting_incident_sum
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) (B : ι → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hHsum : H = ∑ i, B i) (S : Finset ι)
    (hpair : ∀ i j, Commute (B i) (B j))
    (hflip : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * B i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if i ∈ S then -(B i) else B i)
    (K : ℝ) (hK : (∑ i ∈ S, ‖B i‖) ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      2 * Real.exp (|β| * K / 2) * kmsNorm (hermGibbs H hH β) Y := by
  apply kmsNorm_localPauli_commutator_le_incident_bound n H hH β p
    (by rw [hHsum]; exact commute_sum_conjugate_of_pairwise_conjugation_signs _ B S hpair hflip)
    K _ Y
  rw [hHsum]
  exact (norm_incidentHamiltonian_sum_le _ B S hflip).trans hK

/--
For real weighted commuting Hermitian involutions, the bound is the sum of
absolute interaction coefficients affected by the original local proposal.
The terms may have arbitrary supports; no vertex degree or total size occurs.
-/
theorem kmsNorm_localPauli_commutator_le_commuting_weighted_sum
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) (R : ι → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (J : ι → ℝ) (hHsum : H = ∑ i, (J i : ℂ) • R i) (S : Finset ι)
    (hHerm : ∀ i, (R i).IsHermitian) (hInv : ∀ i, R i * R i = 1)
    (hpair : ∀ i j, Commute (R i) (R j))
    (hflip : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * R i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if i ∈ S then -(R i) else R i)
    (K : ℝ) (hK : (∑ i ∈ S, |J i|) ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤
      2 * Real.exp (|β| * K / 2) * kmsNorm (hermGibbs H hH β) Y := by
  have hBpair : ∀ i j, Commute ((J i : ℂ) • R i) ((J j : ℂ) • R j) := by
    intro i j
    change ((J i : ℂ) • R i) * ((J j : ℂ) • R j) =
      ((J j : ℂ) • R j) * ((J i : ℂ) • R i)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [(hpair i j).eq]
    congr 1
    ring
  have hBflip : ∀ i,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * ((J i : ℂ) • R i) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
        if i ∈ S then -((J i : ℂ) • R i) else ((J i : ℂ) • R i) := by
    intro i
    simp only [Matrix.mul_smul, Matrix.smul_mul, hflip i]
    by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false, smul_neg]
  have hBnorm : (∑ i ∈ S, ‖(J i : ℂ) • R i‖) ≤ K := by
    have heq (i : ι) : ‖(J i : ℂ) • R i‖ = |J i| :=
      opNorm_real_smul_hermitian_involution (R i) (hHerm i) (hInv i) (J i)
    simpa only [heq] using hK
  exact kmsNorm_localPauli_commutator_le_commuting_incident_sum
    n H hH β p (fun i => (J i : ℂ) • R i) hHsum S hBpair hBflip K hBnorm Y

end QuantumAlgorithmResearch.GibbsParentHamiltonian
