import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingDllKernel
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option autoImplicit false

-- The incident observable is built from the original H and P, not supplied independently.
example {D : ℕ} (H P : Operator D) (hPP : P * P = 1) :
    P * ((1 / 2 : ℂ) • (H - P * H * P)) =
      -(((1 / 2 : ℂ) • (H - P * H * P)) * P) :=
  incidentHamiltonian_anticommute H P hPP

example {D : ℕ} (H P : Operator D) (hPP : P * P = 1) (z : ℂ) :
    Commute P (NormedSpace.exp (z •
      (incidentHamiltonian H P * incidentHamiltonian H P))) :=
  commute_involution_incidentSquare_exp H P hPP z

-- No [H,P]=0 or [H,Q]=0 premise occurs in the actual proposal results.
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    (physicalFilteredProposal H hH β P).IsHermitian :=
  physicalFilteredProposal_involution_isHermitian H hH β P hP hPP hcomm

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    IsUnit (physicalFilteredProposal H hH β P) :=
  physicalFilteredProposal_involution_isUnit H hH β P hP hPP hcomm

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P * physicalFilteredProposal H hH β P =
      NormedSpace.exp (((-(β ^ 2) : ℝ) : ℂ) •
        (incidentHamiltonian H P * incidentHamiltonian H P)) :=
  physicalFilteredProposal_involution_square H hH β P hP hPP hcomm

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) :
    physicalFilteredProposal H hH β P *
      NormedSpace.exp ((((β ^ 2) / 2 : ℝ) : ℂ) •
        (incidentHamiltonian H P * incidentHamiltonian H P)) = P :=
  physicalFilteredProposal_involution_recover H hH β P hP hPP hcomm

-- This norm is the induced L2 operator norm, not a Frobenius bound.
example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (P : Operator D) (hP : P.IsHermitian) (β : ℝ) :
    ‖NormedSpace.exp (((-(β ^ 2) / 2 : ℝ) : ℂ) •
      (incidentHamiltonian H P * incidentHamiltonian H P))‖ ≤ 1 :=
  opNorm_incidentGaussian_le_one H hH P hP β

example (u v m : ℝ) (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |u⁻¹ - v⁻¹| ≤ (1 / (2 * m ^ 3)) * |u ^ 2 - v ^ 2| :=
  abs_inv_sub_inv_le_square_difference u v m hm hu hv

-- Explicit coefficient, actual total Gibbs norm, and arbitrary matrix Y.
example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hPP : P * P = 1)
    (hcomm : Commute H (P * H * P)) (K : ℝ)
    (hK : ‖(1 / 2 : ℂ) • (H - P * H * P)‖ ≤ K) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β) (P * Y - Y * P) ≤
      (Real.exp (|β| * K + 3 * β ^ 2 * K ^ 2 / 2) + Real.exp (β ^ 2 * K ^ 2 / 2)) *
        kmsNorm (hermGibbs H hH β)
          (physicalFilteredProposal H hH β P * Y - Y * physicalFilteredProposal H hH β P) :=
  kmsNorm_commutator_le_physicalFilteredProposal H hH β P hP hPP hcomm K hK Y

-- The exact original proposal scale survives recovery unchanged.
example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (K : ℝ) (hK : ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    kmsNorm (hermGibbs H hH β)
        ((Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) ≤
      incidentGaussianRecoveryConstant β K * kmsNorm (hermGibbs H hH β)
        (physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Y -
          Y * physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) :=
  kmsNorm_normalizedLocalPauli_commutator_le_physicalFilteredProposal n H hH β p hcomm K hK Y

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ p : Fin n × Fin 3, (kmsInner (hermGibbs H hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
        incidentGaussianRecoveryConstant β K ^ 2 * physicalPauliFilteredGradient n H hH β Y :=
  physicalPauli_bareGradient_le_filteredGradient n H hH β K hcomm hK Y

-- Full original source energy, with both normalization and half mass retained.
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β K : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (hK : ∀ p : Fin n × Fin 3, ‖incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ K)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / (6 * (n : ℝ))) * (∑ p : Fin n × Fin 3,
      (kmsInner (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)).re) ≤
      incidentGaussianRecoveryConstant β K ^ 2 *
        physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
          (thermalSandwich (hermGibbs H hH β) Y) :=
  physicalDllPlainEnergy_ge_bareGradient hn H hH β K hcomm hK Y

-- Kernel recovery needs neither an externally supplied K nor beta > 0.
example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β) :=
  physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting hn H hH β hcomm X

example {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ)
    (hcomm : ∀ p : Fin n × Fin 3, Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hX : ¬ ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs H hH β)) :
    0 < physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalLocalPauliDllPlainEnergy_pos_off_gibbs_of_commuting hn H hH β hcomm X hX

#print axioms physicalFilteredProposal_involution_recover
#print axioms incidentGaussian_inverse_square_scalar_bound
#print axioms kmsNorm_commutator_le_physicalFilteredProposal
#print axioms physicalDllPlainEnergy_ge_bareGradient
#print axioms physicalLocalPauliDllPlainEnergy_eq_zero_iff_of_commuting
