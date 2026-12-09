import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeEven
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsIncidentTimeEvenRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

example (H P : Operator D) : incidentTimeUnitary H P 0 = 1 :=
  incidentTimeUnitary_zero H P

example (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (s t : ℝ) :
    incidentTimeUnitary H P s * incidentTimeUnitary H P t =
      incidentTimeUnitary H P (s + t) :=
  incidentTimeUnitary_mul H hH P hP s t

example (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) :
    (incidentTimeUnitary H P t)ᴴ = incidentTimeUnitary H P (-t) :=
  incidentTimeUnitary_conjTranspose H hH P hP t

example (H : Operator D) (hH : H.IsHermitian) (P : Operator D) (hP : P.IsHermitian)
    (t : ℝ) :
    incidentTimeUnitary H P (t / 2) * incidentTimeUnitary H P (t / 2) =
      incidentTimeUnitary H P t :=
  incidentTimeUnitary_half_mul H hH P hP t

/-- The involution reversal is algebraic and does not assume a Hermitian H. -/
example (H P : Operator D) (hPP : P * P = 1) (t : ℝ) :
    P * incidentTimeUnitary H P t = incidentTimeUnitary H P (-t) * P :=
  involution_mul_incidentTimeUnitary H P hPP t

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (t : ℝ) :
    physicalFilteredProposal H hH β P * incidentTimeUnitary H P t =
      (incidentTimeUnitary H P t)ᴴ * physicalFilteredProposal H hH β P :=
  physicalFilteredProposal_mul_incidentTimeUnitary H hH β P hP hPP hcomm t

/-- The full-time factor 2 follows from two opposite half-time conjugations. -/
example [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian)
    (hcomm : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (incidentTimeUnitary H P (t / 2) * Y * (incidentTimeUnitary H P (t / 2))ᴴ -
          (incidentTimeUnitary H P (t / 2))ᴴ * Y * incidentTimeUnitary H P (t / 2)) ≤
      (2 * |t|) * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
  kmsNorm_incident_halfTime_sub_le H hH β P hP hcomm t Y

/-- One original proposal, arbitrary real beta and arbitrary complex input. -/
example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (t : ℝ) (Y : Operator D) :
    let Q := physicalFilteredProposal H hH β P
    let W := incidentTimeUnitary H P (t / 2)
    let Z := W * Y * Wᴴ - Wᴴ * Y * W
    (kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t Q * Y - Y * physicalRealTimeEvolution H hH t Q) ^ 2 +
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-t) Q * Y - Y * physicalRealTimeEvolution H hH (-t) Q) ^ 2) / 2 -
      kmsNorm (hermGibbs H hH β) (Q * Y - Y * Q) ^ 2 =
        -(kmsInner (hermGibbs H hH β) (Q * Z) (Z * Q)).re :=
  kmsNorm_timeFilteredProposal_even_commutator_identity H hH β P hP hPP hcomm t Y

example [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖incidentHamiltonian H P‖ ≤ K) (t : ℝ) (Y : Operator D) :
    (kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH t (physicalFilteredProposal H hH β P)) ^ 2 +
      kmsNorm (hermGibbs H hH β)
        (physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P) * Y -
          Y * physicalRealTimeEvolution H hH (-t) (physicalFilteredProposal H hH β P)) ^ 2) / 2 ≤
      kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) ^ 2 +
      (4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2) *
        kmsNorm (hermGibbs H hH β)
          (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) ^ 2 :=
  kmsNorm_timeFilteredProposal_even_commutator_le H hH β P hP hPP hcomm K hK t Y

/-- Literal complete-source endpoint with all original labels and no form-gap premise. -/
example {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K L : ℝ) (hL : 0 ≤ L)
    (hcomm : ∀ p : Fin n × Fin 3,
      Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (hinc : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ^ 2) ≤
      L * ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (physicalDllTimePlainEnergy H hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
      physicalDllTimePlainEnergy H hH β (-t) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) / 2 ≤
      (1 + 4 * Real.exp (|β| * K / 2) ^ 2 * t ^ 2 * L *
        incidentGaussianRecoveryConstant β K ^ 2) *
      physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllTimePlainEnergy_even_le_of_incidence hn H hH β K L hL hcomm hK hinc t X

#print axioms involution_mul_incidentTimeUnitary
#print axioms physicalFilteredProposal_mul_incidentTimeUnitary
#print axioms kmsNorm_incident_halfTime_sub_le
#print axioms kmsNorm_timeFilteredProposal_even_commutator_identity
#print axioms kmsNorm_timeFilteredProposal_even_commutator_le
#print axioms physicalPauliFilteredGradient_even_time_le_incident
#print axioms physicalPauliFilteredGradient_even_time_le_of_incidence
#print axioms physicalDllTimePlainEnergy_even_le_of_incidence

end QuantumAlgorithmResearchTests.GibbsIncidentTimeEvenRegression
