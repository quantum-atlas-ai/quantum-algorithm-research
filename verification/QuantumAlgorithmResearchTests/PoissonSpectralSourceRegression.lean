import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSpectralSource
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false
set_option warningAsError true

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical BigOperators

-- Independently spell every binder and conjunct of the public joint contract.
example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (W : Operator (N+2)) (z : Fin (N+2) → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2))) (p : FinDist (Fin (N+2))),
      W ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ ∧
      (∀ j, ‖z j‖ = 1) ∧ (∀ j, gamma j = star (W 0 j)) ∧
      (∀ j, p.prob j = Complex.normSq (gamma j)) ∧ Qatlib.Foundations.PureStateMath.Normalized gamma ∧
      W *ᵥ gamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) ∧
      poissonClock N s * W = W * Matrix.diagonal z ∧
      ∀ a b : ℕ, a ≤ N+1 → b ≤ N+1 →
        (∑ j, (p.prob j : ℂ) * star (z j ^ a) * z j ^ b) =
          (s : ℂ)^(a-b+(b-a)) :=
  poisson_joint_spectral_source N s hs

-- Both endpoint powers use the same basis, state, distribution and phases.
example (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    ∃ (W : Operator (N+2)) (z : Fin (N+2) → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin (N+2))) (p : FinDist (Fin (N+2))),
      (∀ j, gamma j = star (W 0 j)) ∧
      (∀ j, p.prob j = Complex.normSq (gamma j)) ∧
      W *ᵥ gamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin (N+2)) ∧
      poissonClock N s * W = W * Matrix.diagonal z ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ 0) * z j ^ (N+1)) =
        (s : ℂ) ^ (N+1) ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ (N+1)) * z j ^ 0) =
        (s : ℂ) ^ (N+1) ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ (N+1)) * z j ^ (N+1)) = 1 := by
  obtain ⟨W, z, gamma, p, _, _, hgamma, hp, _, hprepare, hintertwine, hm⟩ :=
    poisson_joint_spectral_source N s hs
  refine ⟨W, z, gamma, p, hgamma, hp, hprepare, hintertwine, ?_, ?_, ?_⟩
  · simpa using hm 0 (N+1) (Nat.zero_le _) le_rfl
  · simpa using hm (N+1) 0 le_rfl (Nat.zero_le _)
  · simpa using hm (N+1) (N+1) le_rfl le_rfl

-- N = 0 and s = 0: zero mean, but the shared phase has unit square modulus.
example :
    ∃ (W : Operator 2) (z : Fin 2 → ℂ)
      (gamma : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (p : FinDist (Fin 2)),
      (∀ j, gamma j = star (W 0 j)) ∧
      (∀ j, p.prob j = Complex.normSq (gamma j)) ∧
      W *ᵥ gamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) ∧
      poissonClock 0 0 * W = W * Matrix.diagonal z ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ 0) * z j ^ 1) = 0 ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ 1) * z j ^ 0) = 0 ∧
      (∑ j, (p.prob j : ℂ) * star (z j ^ 1) * z j ^ 1) = 1 := by
  obtain ⟨W, z, gamma, p, _, _, hgamma, hp, _, hprepare, hintertwine, hm⟩ :=
    poisson_joint_spectral_source 0 0 (by norm_num)
  refine ⟨W, z, gamma, p, hgamma, hp, hprepare, hintertwine, ?_, ?_, ?_⟩
  · simpa using hm 0 1 (by norm_num) (by norm_num)
  · simpa using hm 1 0 (by norm_num) (by norm_num)
  · simpa using hm 1 1 (by norm_num) (by norm_num)

-- The negative endpoint exercises conjugation of a real return moment.
example : ∃ (p : FinDist (Fin 2)) (z : Fin 2 → ℂ),
    (∑ j, (p.prob j : ℂ) * star (z j ^ 0) * z j ^ 1) = -1 ∧
    (∑ j, (p.prob j : ℂ) * star (z j ^ 1) * z j ^ 0) = -1 ∧
    (∑ j, (p.prob j : ℂ) * star (z j ^ 1) * z j ^ 1) = 1 := by
  obtain ⟨_, z, _, p, _, _, _, _, _, _, _, hm⟩ :=
    poisson_joint_spectral_source 0 (-1) (by norm_num)
  refine ⟨p, z, ?_, ?_, ?_⟩
  · simpa using hm 0 1 (by norm_num) (by norm_num)
  · simpa using hm 1 0 (by norm_num) (by norm_num)
  · simpa using hm 1 1 (by norm_num) (by norm_num)

noncomputable section

private def columnPhaseW : Operator 2 :=
  Matrix.diagonal (fun j => if j = 0 then Complex.I else 1)

private def endpointZ : Fin 2 → ℂ := fun j => if j = 0 then 1 else -1

private def columnPhaseGamma : Qatlib.Foundations.PureStateMath.QState (Fin 2) :=
  fun j => if j = 0 then -Complex.I else 0

private def zeroWeightSource : FinDist (Fin 2) :=
  ⟨fun j => if j = 0 then 1 else 0,
    by intro j; split_ifs <;> norm_num,
    by simp⟩

-- Rephasing a column by i forces gamma's conjugate phase -i. This actual
-- diagonalization of the N = 0, s = 1 clock also has a zero spectral weight.
example :
    columnPhaseW ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    (∀ j, ‖endpointZ j‖ = 1) ∧
    (∀ j, columnPhaseGamma j = star (columnPhaseW 0 j)) ∧
    (∀ j, zeroWeightSource.prob j = Complex.normSq (columnPhaseGamma j)) ∧
    Qatlib.Foundations.PureStateMath.Normalized columnPhaseGamma ∧
    columnPhaseW *ᵥ columnPhaseGamma = Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) ∧
    poissonClock 0 1 * columnPhaseW = columnPhaseW * Matrix.diagonal endpointZ ∧
    (∀ a b : ℕ, a ≤ 1 → b ≤ 1 →
      (∑ j, (zeroWeightSource.prob j : ℂ) * star (endpointZ j ^ a) *
        endpointZ j ^ b) = (1 : ℂ) ^ (a-b+(b-a))) ∧
    zeroWeightSource.prob 1 = 0 ∧ columnPhaseGamma 0 = -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [columnPhaseW, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def,
        Complex.I_mul_I]
  · intro j
    fin_cases j <;> norm_num [endpointZ]
  · intro j
    fin_cases j <;>
      simp [columnPhaseGamma, columnPhaseW, Matrix.diagonal]
  · intro j
    fin_cases j <;> norm_num [zeroWeightSource, columnPhaseGamma, Complex.normSq]
  · norm_num [Qatlib.Foundations.PureStateMath.Normalized, columnPhaseGamma, Fin.sum_univ_two]
  · ext j
    fin_cases j <;>
      norm_num [columnPhaseW, columnPhaseGamma, Matrix.mulVec, dotProduct,
        Matrix.diagonal, Fin.sum_univ_two, Qatlib.Foundations.PureStateMath.Ket, Complex.I_mul_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [poissonClock, columnPhaseW, endpointZ, Matrix.mul_apply,
        Matrix.diagonal, Fin.sum_univ_two]
  · intro a b _ _
    simp [zeroWeightSource, endpointZ, Fin.sum_univ_two]
  · norm_num [zeroWeightSource]
  · simp [columnPhaseGamma]

#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poisson_joint_spectral_source
