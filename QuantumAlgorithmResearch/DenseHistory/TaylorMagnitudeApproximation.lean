import QuantumAlgorithmResearch.DenseHistory.TaylorHamiltonianPolynomial
import Qatlib.Concepts.LchsSimulation.StaticLchs.StaticNoncommutingLCHS
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-!
The actual finite Taylor word with an arbitrary admissible rational magnitude.
There is no exact p/Q = alpha*abs(tau) premise. The true target differs from
the implemented-magnitude exponential by at most the magnitude error, with
constant one from Hermitian evolution stability.

The source corner is H/alpha and the original controlled-access interpretation
is retained. Only the corner is proved Hermitian; the full supplied V is not
assumed Hermitian. At tau=0 the sign convention is +1 and a nonzero p/Q remains
allowed, with its actual nonzero magnitude error explicitly charged.

This file provides the generic actual quantum consumer. It does not provide
finite approximation data for alpha or an interval-to-integer magnitude
producer; those data and their costs remain explicit input obligations.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeApproximation

open Matrix Qatlib
open TaylorStageAction TaylorRoutedStage TaylorReferenceLCU TaylorPrefixMasses
open TaylorFlagPhases TaylorHamiltonianPolynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def magnitude (p Q : ℕ) : ℝ := (p:ℝ)/Q

/-- Zero time deliberately uses +1, matching the actual zeta_0 = -i. -/
noncomputable def timeSign (τ : ℚ) : ℝ := if τ < 0 then -1 else 1

theorem abs_timeSign (τ : ℚ) : |timeSign τ| = 1 := by
  by_cases ht : τ < 0 <;> simp [timeSign, ht]

theorem timeSign_mul_abs (τ : ℚ) : timeSign τ * |(τ:ℝ)| = (τ:ℝ) := by
  by_cases ht : τ < 0
  · have htr : (τ:ℝ) < 0 := by exact_mod_cast ht
    simp only [timeSign, if_pos ht, abs_of_neg htr]
    ring
  · have htr : 0 ≤ (τ:ℝ) := by exact_mod_cast (le_of_not_gt ht)
    simp only [timeSign, if_neg ht, abs_of_nonneg htr, one_mul]

theorem zeta_timeSign (τ : ℚ) :
    zeta (negativeTime τ) = -Complex.I * (timeSign τ:ℂ) := by
  rw [zeta_time]
  by_cases ht : τ < 0 <;> simp [timeSign, ht]

theorem magnitude_nonneg (p Q : ℕ) : 0 ≤ magnitude p Q := by
  unfold magnitude
  positivity

theorem magnitude_range (p Q : ℕ) (hQ : 0 < Q) (hp : 2*p ≤ Q) :
    0 ≤ magnitude p Q ∧ magnitude p Q ≤ 1/2 := by
  refine ⟨magnitude_nonneg p Q, ?_⟩
  have hc := (Rat.cast_le (K := ℝ)).2 (TaylorLengthWeights.ratio_range p Q hQ hp).2
  push_cast at hc
  exact hc

theorem magnitude_cast (p Q : ℕ) : (magnitude p Q:ℂ) = (p:ℂ)/Q := by
  simp only [magnitude, Complex.ofReal_div, Complex.ofReal_natCast]

section GenericMatrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Hermitian matrix actually evolved at unit time by the magnitude-rho
Taylor polynomial. The physical instruction constructor never calls this matrix. -/
noncomputable def approximateHamiltonian (B : Matrix I I ℂ) (p Q : ℕ) (τ : ℚ) :
    Matrix I I ℂ := (timeSign τ*magnitude p Q) • B

omit [Fintype I] [DecidableEq I] in
private theorem normalized_corner_real (H B : Matrix I I ℂ) (α : ℝ)
    (hB : B = (α:ℂ)⁻¹ • H) : B = (α⁻¹:ℝ) • H := by
  rw [hB]
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  exact congrArg (fun z : ℂ => z * H i j) (Complex.ofReal_inv α).symm

omit [Fintype I] [DecidableEq I] in
theorem normalized_corner_hermitian (H B : Matrix I I ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hB : B = (α:ℂ)⁻¹ • H) : B.IsHermitian := by
  rw [normalized_corner_real H B α hB]
  exact hH.smul (by simp [IsSelfAdjoint])

theorem normalized_corner_norm_le (H B : Matrix I I ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (hB : B = (α:ℂ)⁻¹ • H) : ‖B‖ ≤ 1 := by
  rw [normalized_corner_real H B α hB, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
  exact (mul_le_mul_of_nonneg_left hHnorm (inv_nonneg.mpr hα.le)).trans_eq
    (inv_mul_cancel₀ (ne_of_gt hα))

omit [Fintype I] [DecidableEq I] in
theorem approximateHamiltonian_hermitian (B : Matrix I I ℂ) (hB : B.IsHermitian)
    (p Q : ℕ) (τ : ℚ) : (approximateHamiltonian B p Q τ).IsHermitian :=
  hB.smul (by simp [IsSelfAdjoint])

omit [Fintype I] [DecidableEq I] in
/-- The true time-scaled H has the same normalized corner with its true
magnitude. This identity never divides by time and includes tau=0. -/
theorem original_scaled_hamiltonian (H B : Matrix I I ℂ)
    (α : ℝ) (hα : 0 < α) (τ : ℚ) (hB : B = (α:ℂ)⁻¹ • H) :
    (timeSign τ*(α*|(τ:ℝ)|)) • B = (τ:ℝ) • H := by
  rw [normalized_corner_real H B α hB, smul_smul]
  apply congrArg (fun r : ℝ => r • H)
  calc
    (timeSign τ*(α*|(τ:ℝ)|))*α⁻¹ =
        (timeSign τ*|(τ:ℝ)|)*(α*α⁻¹) := by ring
    _ = (τ:ℝ) := by
      rw [mul_inv_cancel₀ (ne_of_gt hα), mul_one, timeSign_mul_abs]

/-- Convert the original actual zeta and rational magnitude to a real
Hermitian generator. No exact input magnitude relation is used. -/
theorem approximate_exponential (B : Matrix I I ℂ) (p Q : ℕ) (τ : ℚ) :
    NormedSpace.exp ((((p:ℂ)/Q)*zeta (negativeTime τ)) • B) =
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution (approximateHamiltonian B p Q τ) 1 := by
  change NormedSpace.exp ((((p:ℂ)/Q)*zeta (negativeTime τ)) • B) =
    NormedSpace.exp ((-Complex.I*(1:ℂ)) • ((timeSign τ*magnitude p Q) • B))
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  apply congrArg NormedSpace.exp
  apply congrArg (fun c : ℂ => c • B)
  rw [zeta_timeSign]
  calc
    (p:ℂ)/Q * (-Complex.I * (timeSign τ:ℂ)) =
        (-Complex.I * 1) * ((timeSign τ:ℂ) * (magnitude p Q:ℂ)) := by
      rw [magnitude_cast]
      ring
    _ = (-Complex.I * 1) * (((timeSign τ * magnitude p Q : ℝ):ℂ)) :=
      congrArg (fun z : ℂ => (-Complex.I * 1) * z)
        (Complex.ofReal_mul (timeSign τ) (magnitude p Q)).symm

private theorem evolution_real_scale (H : Matrix I I ℂ) (s t : ℝ) :
    Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution (s • H) t =
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (s*t) := by
  unfold Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution
  apply congrArg NormedSpace.exp
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- The implemented and true Hermitian generators differ only by the
magnitude discrepancy, without a dimension or exponential prefactor. -/
theorem approximate_hamiltonian_error (H B : Matrix I I ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (hB : B = (α:ℂ)⁻¹ • H) (p Q : ℕ) (τ : ℚ) :
    ‖approximateHamiltonian B p Q τ - (τ:ℝ) • H‖ ≤
      abs (magnitude p Q - α*abs (τ:ℝ)) := by
  rw [← original_scaled_hamiltonian H B α hα τ hB, approximateHamiltonian, ← sub_smul]
  have hs : timeSign τ*magnitude p Q-timeSign τ*(α*|(τ:ℝ)|) =
      timeSign τ*(magnitude p Q-α*|(τ:ℝ)|) := by ring
  rw [hs, norm_smul, Real.norm_eq_abs, abs_mul, abs_timeSign, one_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (normalized_corner_norm_le H B α hα hHnorm hB)

set_option maxHeartbeats 800000 in
/-- Constant-one target perturbation from true Hermitian exponential stability.
The supplied V need not be Hermitian; only its original H/alpha corner is. -/
theorem approximation_target_error (H B : Matrix I I ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (hB : B = (α:ℂ)⁻¹ • H) (p Q : ℕ) (τ : ℚ) :
    ‖Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution (approximateHamiltonian B p Q τ) 1 -
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ)‖ ≤
      abs (magnitude p Q - α*abs (τ:ℝ)) := by
  have hBh := normalized_corner_hermitian H B hH α hB
  have htH : ((τ:ℝ) • H).IsHermitian := hH.smul (by simp [IsSelfAdjoint])
  have h := static_lchs_hamiltonian_evolution_stability
    (approximateHamiltonian B p Q τ) ((τ:ℝ) • H)
    (approximateHamiltonian_hermitian B hBh p Q τ) htH 1
  rw [evolution_real_scale H (τ:ℝ) 1, mul_one, abs_one, one_mul] at h
  exact h.trans (approximate_hamiltonian_error H B α hα hHnorm hB p Q τ)

theorem magnitude_generator_norm (B : Matrix I I ℂ) (hB : ‖B‖ ≤ 1)
    (p Q : ℕ) (τ : ℚ) :
    ‖(((p:ℂ)/Q)*zeta (negativeTime τ)) • B‖ ≤ magnitude p Q := by
  have hc : ‖(p:ℂ)/Q‖ = magnitude p Q := by
    simp [magnitude]
  rw [norm_smul, norm_mul, zeta_norm, mul_one, hc]
  exact mul_le_of_le_one_right (magnitude_nonneg p Q) hB

end GenericMatrix

/-- Partial-series error uses the actual admissible magnitude rho, not an
unknown exact alpha*abs(tau). The derived corner norm bound supplies contraction. -/
theorem taylor_remainder_to_approximation (p Q K a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H) :
    ‖TaylorActualLCU.taylorTarget p Q K a n τ V seed -
      Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution
        (approximateHamiltonian (compress (encodingFiber seed) V (encodingFiber seed)) p Q τ) 1‖ ≤
      2*(magnitude p Q)^(K+1)/((K+1).factorial:ℝ) := by
  rw [TaylorActualLCU.taylorTarget, phased_sum_matrixPolynomial]
  have hr := magnitude_range p Q hQpos hp
  have hn := normalized_corner_norm_le H _ α hα hHnorm hcorner
  have ht := matrix_exp_remainder
    ((((p:ℂ)/Q)*zeta (negativeTime τ)) •
      compress (encodingFiber seed) V (encodingFiber seed))
    (magnitude p Q) K hr.1 (by linarith only [hr.2])
    (magnitude_generator_norm _ hn p Q τ)
  rw [approximate_exponential] at ht
  exact ht

/-- Preparation error after normalization two, plus the actual-rho Taylor tail. -/
noncomputable def taylorError (p Q K k : ℕ) : ℝ :=
  4*(1/(2:ℝ)^k)+2*(magnitude p Q)^(K+1)/((K+1).factorial:ℝ)

/-- The original-H target also charges the finite magnitude mismatch. -/
noncomputable def totalError (p Q K k : ℕ) (α : ℝ) (τ : ℚ) : ℝ :=
  taylorError p Q K k + abs (magnitude p Q - α*abs (τ:ℝ))

theorem taylorError_nonneg (p Q K k : ℕ) : 0 ≤ taylorError p Q K k := by
  have hr := magnitude_nonneg p Q
  unfold taylorError
  positivity

theorem totalError_nonneg (p Q K k : ℕ) (α : ℝ) (τ : ℚ) :
    0 ≤ totalError p Q K k α τ :=
  add_nonneg (taylorError_nonneg p Q K k) (abs_nonneg _)

set_option maxHeartbeats 800000 in
/-- The same actual finite program encodes its implemented-magnitude evolution.
There is no exact magnitude/time premise and no assumption of ideal actual support. -/
theorem actual_approximate_encoding (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H) :
    BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution
        (approximateHamiltonian (compress (encodingFiber seed) V (encodingFiber seed)) p Q τ) 1)
      (evaluate Qsrc (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      2 (taylorError p Q K k) := by
  refine ⟨TaylorActualLCU.actual_unitary (TaylorWeightedPolynomial.lengthTable p Q K)
      k K a n τ V hV Qsrc hsrc,
    TaylorActualLCU.initialFrame_isometry _ K a n seed,
    TaylorActualLCU.initialFrame_isometry _ K a n seed,
    by norm_num, taylorError_nonneg p Q K k, ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_sub_rev]
  have ha := TaylorActualLCU.actual_normalized_taylor_error p Q K k a n hQpos hp τ
    V hV Qsrc hsrc seed
  have ht := taylor_remainder_to_approximation p Q K a n hQpos hp τ H α hα hHnorm
    V seed hcorner
  let C := (2:ℂ) • compress
    (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
    (evaluate Qsrc (TaylorQueryInstructions.compile
      (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
    (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
  let T := TaylorActualLCU.taylorTarget p Q K a n τ V seed
  let U := Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution
    (approximateHamiltonian (compress (encodingFiber seed) V (encodingFiber seed)) p Q τ) 1
  change ‖C-U‖ ≤ taylorError p Q K k
  calc
    ‖C-U‖ = ‖(C-T)+(T-U)‖ := by congr 1; abel
    _ ≤ ‖C-T‖+‖T-U‖ := norm_add_le _ _
    _ ≤ taylorError p Q K k := add_le_add ha ht

set_option maxHeartbeats 800000 in
/-- General original-H evolution consumer for any actual admissible p,Q.
The exact-condition hypothesis is removed and replaced by its explicit error. -/
theorem actual_scale_two_encoding (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H) :
    BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
      (evaluate Qsrc (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
      2 (totalError p Q K k α τ) := by
  have hbase := actual_approximate_encoding p Q K k a n hQpos hp τ H α hα hHnorm
    V hV Qsrc hsrc seed hcorner
  have htarget :
      ‖Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ) -
        Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution
          (approximateHamiltonian (compress (encodingFiber seed) V (encodingFiber seed)) p Q τ) 1‖ ≤
        abs (magnitude p Q-α*abs (τ:ℝ)) := by
    rw [norm_sub_rev]
    exact approximation_target_error H _ hH α hα hHnorm hcorner p Q τ
  exact hbase.perturb (abs_nonneg _) htarget

set_option maxHeartbeats 800000 in
/-- Same actual circuit, original target and paid resources, without hparam.
This is not a producer for finite information about an arbitrary real alpha. -/
theorem actual_hamiltonian_consumer (p Q K k a n : ℕ) (hQpos : 0 < Q)
    (hp : 2*p ≤ Q) (τ : ℚ) (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian)
    (α : ℝ) (hα : 0 < α) (hHnorm : ‖H‖ ≤ α)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n)
      (Physical (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n) ℂ)
    (hsrc : ∀ hK : 0 < K, Qsrc = portOracle
      (width (TaylorWeightedPolynomial.lengthTable p Q K)) K a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed) = (α:ℂ)⁻¹ • H) :
    Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
      BlockEncoding (Qatlib.Concepts.QspSimulation.Achievability.hamiltonianEvolution H (τ:ℝ))
        (evaluate Qsrc (TaylorQueryInstructions.compile
          (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)))
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        (initialFrame (TaylorWeightedPolynomial.lengthTable p Q K) K a n seed)
        2 (totalError p Q K k α τ) ∧
      adjointQueryCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) = K ∧
      adjointGateCount (TaylorQueryInstructions.compile
        (TaylorActualLCU.instructions (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ)) ≤
        2*(TaylorPreparationPlacement.instructions (TaylorWeightedPolynomial.lengthTable p Q K)
          k K a n).length +
          K*(1200*width (TaylorWeightedPolynomial.lengthTable p Q K)+604+6*a)+
            1200*width (TaylorWeightedPolynomial.lengthTable p Q K)+606 :=
  ⟨target_unitary H hH τ,
    actual_scale_two_encoding p Q K k a n hQpos hp τ H hH α hα hHnorm
      V hV Qsrc hsrc seed hcorner,
    (TaylorActualLCU.compiled_resources (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ).1,
    (TaylorActualLCU.compiled_resources (TaylorWeightedPolynomial.lengthTable p Q K) k K a n τ).2⟩

end QuantumAlgorithmResearch.DenseHistory.TaylorMagnitudeApproximation
