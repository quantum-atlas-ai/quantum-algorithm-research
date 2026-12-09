import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict consumers of the complete incident-time propagation interface. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false

section

variable {D : ℕ}

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hc : Commute H (P * H * P)) (t : ℝ) :
    physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) =
      physicalFilteredProposal H hH β P *
        NormedSpace.exp ((((-2 * t : ℝ) : ℂ) * Complex.I) •
          ((1 / 2 : ℂ) • (H - P * H * P))) :=
  physicalRealTimeEvolution_filtered_involution H hH β P hP hPP hc t

example [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (P : Operator D) (hP : P.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((((-2 * t : ℝ) : ℂ) * Complex.I) •
      incidentHamiltonian H P)‖ ≤ 1 :=
  opNorm_incidentTimeUnitary_le_one H hH P hP t

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian)
    (hc : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (incidentTimeUnitary H P t * Y - Y * incidentTimeUnitary H P t) ≤
      2 * |t| * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
  kmsNorm_incidentTimeUnitary_commutator_le H hH β P hP hc t Y

example [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hc : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P)) ≤
      kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) +
      2 * Real.exp (|β| * K / 2) * |t| *
        kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
  kmsNorm_timeFilteredProposal_commutator_le H hH β P hP hPP hc K hK t Y

example (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (A * physicalRealTimeEvolution H hH (-t) Y -
          physicalRealTimeEvolution H hH (-t) Y * A) =
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t A * Y -
          Y * physicalRealTimeEvolution H hH t A) :=
  kmsNorm_commutator_evolved_input H hH β t A Y

example (H : Operator D) (hH : H.IsHermitian)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hc : Commute H (P * H * P)) (t : ℝ) :
    physicalRealTimeEvolution H hH t P = P * incidentTimeUnitary H P t := by
  simpa only [physicalFilteredProposal_zero] using
    physicalRealTimeEvolution_filtered_involution H hH 0 P hP hPP hc t

end

example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian)
    (β t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalPauliFilteredGradient 0 H hH β
      (physicalRealTimeEvolution H hH (-t) Y) = 0 := by
  simp [physicalPauliFilteredGradient]

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hc : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β (physicalRealTimeEvolution H hH (-t) Y) ≤
      2 * physicalPauliFilteredGradient n H hH β Y +
      (8 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
            Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2 :=
  physicalPauliFilteredGradient_time_le_incident n H hH β K hc hK t Y

example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hi : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (2 + 8 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllTimePlainEnergy_le_of_incidence hn H hH β K L hL hc hK hi t X

#print axioms physicalRealTimeEvolution_filtered_involution
#print axioms kmsNorm_timeFilteredProposal_commutator_le
#print axioms kmsNorm_commutator_evolved_input
#print axioms physicalPauliFilteredGradient_time_le_incident
#print axioms physicalDllTimePlainEnergy_le_of_incidence
