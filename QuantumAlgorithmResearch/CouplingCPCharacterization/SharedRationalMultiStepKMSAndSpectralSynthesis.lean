import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCanonicalAndReversibleSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralErgodicAndSpectralSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Multi-step KMS symmetry, Hilbert–Schmidt self-adjointness, and spectral-trajectory synthesis for the shared rational bank

This module connects the multi-step ergodic-spectral theory, iterated KMS diagonal duality,
iterated Hilbert–Schmidt self-adjointness, and classical Dirichlet forms
(`GeneralErgodicAndSpectralSynthesis`) with the compiled shared-register step channels and
logarithmic trajectory precision schedules (`SharedRationalCanonicalAndReversibleSynthesis`):

1. **Multi-Step Involution Equivariance, Compiled Coupling Symmetry, and $t$-Step Matrix-Unit / KMS Identities**:
   - `compiledStepCoupling_symmetric`, `stepKrausChannel_compiledStepKraus_transpose`,
     `stepKrausChannel_compiledStepKraus_iterate_transpose`,
     `stepKrausChannel_iterate_conjTranspose`, `weightedLift_iter_conjTranspose`, and
     `weightedLift_iter_transpose`: exact pair-exchange symmetry of `compiledStepCoupling` and
     $t$-step transpose / conjugate-transpose equivariance of both `stepKrausChannel` and
     `weightedLift`.
   - `weightedLift_iter_diagonal_kms_symmetry_mul` and
     `weightedLift_iter_single_entry_symm_of_amplitudeReversible`: $t$-step multiplicative KMS
     diagonal symmetry under `DetailedBalanced` and $t$-step matrix-unit entry symmetry under
     `AmplitudeReversible`.
2. **Multi-Step Approximate KMS, Matrix-Unit, and Hilbert–Schmidt Bounds Along Iterated Trajectories**:
   - `iterated_channel_diagonal_kms_approx`, `iterated_channel_diagonal_kms_precision_budget`,
     `iterated_channel_single_entry_symm_approx`,
     `iterated_channel_single_entry_symm_precision_budget`,
     `iterated_channel_hilbertSchmidt_approx`, and `iterated_channel_trace_approx`.
3. **Unified Multi-Step KMS, Hilbert–Schmidt, and Trajectory Precision Synthesis + `Fin 3` Instantiations**:
   - `sharedRationalMultiStepKMSAndSpectral_refresh_synthesis`,
     `sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis`,
     `sharedRationalRefreshSwap3_multiStepKMS_synthesis`, and
     `sharedRationalLazySwap3_multiStepReversible_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Multi-Step Involution Equivariance, Compiled Coupling Symmetry, and $t$-Step Matrix-Unit / KMS Identities -/

/-- Pair-exchange symmetry of the effective compiled coupling `compiledStepCoupling`:
exchanging `(a, x)` with `(b, y)` leaves `compiledStepCoupling` invariant. -/
theorem compiledStepCoupling_symmetric {n r : ℕ}
    (S : CouplingSource (Fin n)) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (a b x y : Fin n) :
    compiledStepCoupling S hn_r dirsOf b a y x =
      compiledStepCoupling S hn_r dirsOf a b x y := by
  unfold compiledStepCoupling
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `stepKrausChannel (compiledStepKraus S π hn_r dirsOf)` commutes with matrix transpose. -/
theorem stepKrausChannel_compiledStepKraus_transpose {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A).transpose =
      stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A.transpose := by
  ext x y
  simp only [Matrix.transpose_apply, stepKrausChannel_compiledStepKraus_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [compiledStepCoupling_symmetric S hn_r dirsOf a b x y]
  ring

/-- Every $t$-step iterate of `stepKrausChannel (compiledStepKraus S π hn_r dirsOf)` commutes
with matrix transpose. -/
theorem stepKrausChannel_compiledStepKraus_iterate_transpose {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A).transpose =
      ((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A.transpose := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      stepKrausChannel_compiledStepKraus_transpose, ih]

/-- Every $t$-step iterate of `stepKrausChannel K` commutes with conjugate transpose (`†`). -/
theorem stepKrausChannel_iterate_conjTranspose {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) (t : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (((stepKrausChannel K)^[t]) A).conjTranspose =
      ((stepKrausChannel K)^[t]) A.conjTranspose := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      stepKrausChannel_conjTranspose, ih]

/-- Every $t$-step iterate `(weightedLift S π)^[t]` commutes with conjugate transpose (`†`). -/
theorem weightedLift_iter_conjTranspose {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (((weightedLift S π)^[t]) A).conjTranspose =
      ((weightedLift S π)^[t]) A.conjTranspose := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      weightedLift_conjTranspose, ih]

/-- Every $t$-step iterate `(weightedLift S π)^[t]` commutes with matrix transpose. -/
theorem weightedLift_iter_transpose {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (((weightedLift S π)^[t]) A).transpose =
      ((weightedLift S π)^[t]) A.transpose := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      weightedLift_transpose, ih]

/-- Multiplicative $t$-step diagonal KMS symmetry of `(weightedLift S π)^[t]` on unweighted
diagonal basis units `Matrix.single x x 1`. -/
theorem weightedLift_iter_diagonal_kms_symmetry_mul {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (a x : Fin n) :
    (π.prob x : ℂ) * ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ)) a a =
      (π.prob a : ℂ) * ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ)) x x := by
  have hscale (u v : Fin n) :
      (π.prob u : ℂ) * ((weightedLift S π)^[t]) (Matrix.single u u (1 : ℂ)) v v =
        ((weightedLift S π)^[t]) (Matrix.single u u (π.prob u : ℂ)) v v := by
    rw [weightedLift_iter_diagonal, weightedLift_iter_diagonal]
    simp only [Matrix.single_apply, and_self, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  rw [hscale x a, hscale a x]
  exact weightedLift_iter_diagonal_kms_symmetry S π hDB t a x

private theorem trace_single_conjTranspose_mul {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    Matrix.trace ((Matrix.single a b (1 : ℂ)).conjTranspose * M) = M a b := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

private theorem trace_conjTranspose_mul_single {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    Matrix.trace (M.conjTranspose * Matrix.single x y (1 : ℂ)) = M.conjTranspose y x := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_and]

/-- Multi-step ($t$-step) matrix-unit entry symmetry of `(weightedLift S π)^[t]` under
two-copy amplitude reversibility `S.AmplitudeReversible π.prob`. -/
theorem weightedLift_iter_single_entry_symm_of_amplitudeReversible {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (a b x y : Fin n) :
    ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ)) a b =
      ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ)) x y := by
  have htr := trace_conjTranspose_weightedLift_iter_mul_eq S π hAR t
    (Matrix.single a b (1 : ℂ)) (Matrix.single x y (1 : ℂ))
  rw [trace_single_conjTranspose_mul, trace_conjTranspose_mul_single,
    weightedLift_iter_conjTranspose] at htr
  have hsingle :
      (Matrix.single a b (1 : ℂ)).conjTranspose = (Matrix.single a b (1 : ℂ)).transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.single_apply]
  rw [hsingle, ← weightedLift_iter_transpose] at htr
  exact htr

/-! ## Part 2: Multi-Step Approximate KMS, Matrix-Unit, and Hilbert–Schmidt Bounds Along Iterated Trajectories -/

/-- Multi-step ($t$-step) approximate diagonal KMS symmetry for any $t$-step map `Ψ_t`
approximating `(weightedLift S π)^[t]` within entrywise error `δ_t` on diagonal basis units. -/
theorem iterated_channel_diagonal_kms_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (a x : Fin n)
    (hx : ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t)
    (ha : ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) :
    ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
      (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
      (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * δ_t := by
  have hkms := weightedLift_iter_diagonal_kms_symmetry_mul S π hDB t a x
  have hsplit :
      (π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x =
      (π.prob x : ℂ) *
          ((Ψ_t (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a) -
        (π.prob a : ℂ) *
          ((Ψ_t (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x) := by
    simp only [Matrix.sub_apply]
    linear_combination hkms
  rw [hsplit]
  have htri := norm_sub_le
    ((π.prob x : ℂ) *
      ((Ψ_t (Matrix.single x x (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a))
    ((π.prob a : ℂ) *
      ((Ψ_t (Matrix.single a a (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x))
  rw [norm_mul, norm_mul] at htri
  have h1 := mul_le_mul_of_nonneg_left hx (norm_nonneg (π.prob x : ℂ))
  have h2 := mul_le_mul_of_nonneg_left ha (norm_nonneg (π.prob a : ℂ))
  linarith

/-- Logarithmic precision-schedule specialization of `iterated_channel_diagonal_kms_approx`:
when `trajectoryCompilationPrecision t B_M K ≤ k` and
`δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, the $t$-step diagonal KMS defect is
at most `(‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem iterated_channel_diagonal_kms_precision_budget {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    {t B_M K k : ℕ} (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (a x : Fin n)
    (hx : ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t)
    (ha : ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) :
    ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
      (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
      (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1) := by
  have hkms := iterated_channel_diagonal_kms_approx S π hDB t Ψ_t δ_t a x hx ha
  have hbud := hδ_t.trans (trajectoryCompilationPrecision_step_error_budget t B_M K k hk)
  have hnonneg : 0 ≤ ‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  exact hkms.trans (mul_le_mul_of_nonneg_left hbud hnonneg)

/-- Multi-step ($t$-step) approximate matrix-unit entry symmetry for any $t$-step map `Ψ_t`
approximating `(weightedLift S π)^[t]` within entrywise error `δ_t` under `AmplitudeReversible`. -/
theorem iterated_channel_single_entry_symm_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (a b x y : Fin n)
    (hxy : ‖(Ψ_t (Matrix.single x y (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b‖ ≤ δ_t)
    (hab : ‖(Ψ_t (Matrix.single a b (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y‖ ≤ δ_t) :
    ‖Ψ_t (Matrix.single x y (1 : ℂ)) a b - Ψ_t (Matrix.single a b (1 : ℂ)) x y‖ ≤
      2 * δ_t := by
  have hsym := weightedLift_iter_single_entry_symm_of_amplitudeReversible S π hAR t a b x y
  have hsplit :
      Ψ_t (Matrix.single x y (1 : ℂ)) a b - Ψ_t (Matrix.single a b (1 : ℂ)) x y =
      (Ψ_t (Matrix.single x y (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b -
      (Ψ_t (Matrix.single a b (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y := by
    simp only [Matrix.sub_apply]
    linear_combination hsym
  rw [hsplit]
  have htri := norm_sub_le
    ((Ψ_t (Matrix.single x y (1 : ℂ)) -
      ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b)
    ((Ψ_t (Matrix.single a b (1 : ℂ)) -
      ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y)
  linarith

/-- Logarithmic precision-schedule specialization of `iterated_channel_single_entry_symm_approx`:
when `trajectoryCompilationPrecision t B_M K ≤ k` and
`δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, the $t$-step matrix-unit symmetry
defect is at most `(1 / 2 : ℝ) ^ K`. -/
theorem iterated_channel_single_entry_symm_precision_budget {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob)
    {t B_M K k : ℕ} (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (a b x y : Fin n)
    (hxy : ‖(Ψ_t (Matrix.single x y (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b‖ ≤ δ_t)
    (hab : ‖(Ψ_t (Matrix.single a b (1 : ℂ)) -
        ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y‖ ≤ δ_t) :
    ‖Ψ_t (Matrix.single x y (1 : ℂ)) a b - Ψ_t (Matrix.single a b (1 : ℂ)) x y‖ ≤
      (1 / 2 : ℝ) ^ K := by
  have hsym := iterated_channel_single_entry_symm_approx S π hAR t Ψ_t δ_t a b x y hxy hab
  have hbud := hδ_t.trans (trajectoryCompilationPrecision_step_error_budget t B_M K k hk)
  have htwo := two_part_precision_budget_le K hbud hbud
  linarith

/-- Multi-step ($t$-step) Hilbert–Schmidt self-adjointness defect bound for any $t$-step map
`Ψ_t` relative to `(weightedLift S π)^[t]` under `AmplitudeReversible`. -/
theorem iterated_channel_hilbertSchmidt_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob)
    (t : ℕ) (Ψ_t : Operator n → Operator n)
    (A B : Operator n) :
    ‖Matrix.trace (A.conjTranspose * Ψ_t B) -
        Matrix.trace ((Ψ_t A).conjTranspose * B)‖ ≤
      ‖Matrix.trace (A.conjTranspose * (Ψ_t B - ((weightedLift S π)^[t]) B))‖ +
        ‖Matrix.trace ((Ψ_t A - ((weightedLift S π)^[t]) A).conjTranspose * B)‖ := by
  have hhs := trace_conjTranspose_weightedLift_iter_mul_eq S π hAR t A B
  have hsplit :
      Matrix.trace (A.conjTranspose * Ψ_t B) -
        Matrix.trace ((Ψ_t A).conjTranspose * B) =
      Matrix.trace (A.conjTranspose * (Ψ_t B - ((weightedLift S π)^[t]) B)) -
        Matrix.trace ((Ψ_t A - ((weightedLift S π)^[t]) A).conjTranspose * B) := by
    rw [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.trace_sub]
    linear_combination hhs
  rw [hsplit]
  exact norm_sub_le _ _

/-- Exact $t$-step trace-preservation residual identity for any $t$-step map `Ψ_t`. -/
theorem iterated_channel_trace_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (A : Operator n) :
    Matrix.trace (Ψ_t A) - Matrix.trace A =
      Matrix.trace (Ψ_t A - ((weightedLift S π)^[t]) A) := by
  rw [Matrix.trace_sub, trace_weightedLift_iter_eq_trace S π t A]

/-! ## Part 3: Unified Multi-Step KMS, Hilbert–Schmidt, and Trajectory Precision Synthesis + `Fin 3` Instantiations -/

/-- Unified multi-step KMS, Dirichlet-variance, and trajectory precision synthesis for
`refreshSource S π (α_q : ℝ) hα0 hα1` on the shared physical register:
combines `sharedRationalDetailedBalancedRefreshTrajectory_synthesis` with $m$-step detailed balance
of `iterKernel`, $m$-step diagonal KMS symmetry, $m$-step trace orthogonality of the stationary
deviation, $m$-step conjugate-transpose and transpose equivariance of `stepKrausChannel`, and the
exact Dirichlet-form decomposition `(1 - α_q) * dirichletForm S + α_q * Var_π`. -/
theorem sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
      (refreshRationalKernel P π_q α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
              (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
        (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    (∀ (m : ℕ) (a x : Fin n),
      π.prob x * iterKernel S_ref m a x = π.prob a * iterKernel S_ref m x a) ∧
    (∀ (m : ℕ) (a x : Fin n),
      ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (π.prob x : ℂ)) a a =
        ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B : Operator n),
      Matrix.trace (((weightedLift S_ref π_ref)^[m]) B -
        (Matrix.trace B) • sourceTarget π) = 0) ∧
    (∀ (m : ℕ) (B : Operator n),
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).conjTranspose =
        ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.conjTranspose ∧
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).transpose =
        ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.transpose) ∧
    (∀ f : Fin n → ℝ,
      dirichletForm S_ref π.prob f =
        (1 - (α_q : ℝ)) * dirichletForm S π.prob f +
          (α_q : ℝ) * ∑ x : Fin n, π.prob x * (f x - ∑ y : Fin n, π.prob y * f y) ^ 2) ∧
    S_ref.DetailedBalanced π.prob ∧
    (∀ a x : Fin n,
      weightedLift S_ref π_ref (Matrix.single x x (π.prob x : ℂ)) a a =
        weightedLift S_ref π_ref (Matrix.single a a (π.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).IsHermitian) ∧
    (∀ a x : Fin n,
      ‖(π.prob x : ℂ) *
          stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
            (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) *
          stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
            (Matrix.single a a (1 : ℂ)) x x‖ ≤
        (‖(π.prob x : ℂ)‖ *
            ‖(sourceAmplitude π_ref a * sourceAmplitude π_ref a) /
              (sourceAmplitude π_ref x * sourceAmplitude π_ref x)‖ +
          ‖(π.prob a : ℂ)‖ *
            ‖(sourceAmplitude π_ref x * sourceAmplitude π_ref x) /
              (sourceAmplitude π_ref a * sourceAmplitude π_ref a)‖) *
          (1 / (2 : ℝ) ^ (k + 2))) ∧
    CompletelyPositive (weightedMap S_ref π_ref) ∧
    (∀ x y : Fin n, SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hDB_ref := detailedBalanced_refreshSource S π (α_q : ℝ) hα0 hα1 hDB
  have hn_r : n ≤ 2 ^ T.registerBits :=
    (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
      (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
  have hsyn := sharedRationalDetailedBalancedRefreshTrajectory_synthesis (R := R)
    S π hDB hCP C P π_q hC hP hπ α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  have hdir (f : Fin n → ℝ) :
      dirichletForm (refreshSource S π (α_q : ℝ) hα0 hα1) π.prob f =
        (1 - (α_q : ℝ)) * dirichletForm S π.prob f +
          (α_q : ℝ) * ∑ x : Fin n, π.prob x * (f x - ∑ y : Fin n, π.prob y * f y) ^ 2 := by
    dsimp [refreshSource]
    rw [dirichletForm_twoWaySource,
      dirichletForm_coalescingSource_eq_variance π.prob π.positive π.normalized f]
  exact ⟨fun m a x => detailedBalanced_iterKernel _ π.prob hDB_ref m a x,
    fun m a x => weightedLift_iter_diagonal_kms_symmetry
      (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) hDB_ref m a x,
    fun m B => trace_weightedLift_iter_sub_sourceTarget_eq_zero
      (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) m B,
    fun m B => ⟨stepKrausChannel_iterate_conjTranspose _ m B,
      stepKrausChannel_compiledStepKraus_iterate_transpose _ _ hn_r checked m B⟩,
    hdir, hsyn⟩

/-- Unified multi-step Hilbert–Schmidt, KMS, Dirichlet, and trajectory precision synthesis for
`lazySource S (α_q : ℝ) hα0 hα1` on the shared physical register:
combines `sharedRationalAmplitudeReversibleLazyTrajectory_synthesis` with $m$-step detailed balance
of `iterKernel`, $m$-step diagonal KMS symmetry, $m$-step Hilbert–Schmidt self-adjointness,
$m$-step matrix-unit entry symmetry, $m$-step conjugate-transpose and transpose equivariance of
`stepKrausChannel`, and the exact Dirichlet-form scaling `α_q * dirichletForm S`. -/
theorem sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (hAR : S.AmplitudeReversible π.prob)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m]) A)) -
            Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
              (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lazy := lazySource S (α_q : ℝ) hα0 hα1
    let π_lazy := lazyLaw S (α_q : ℝ) hα0 hα1 π
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    (∀ (m : ℕ) (a x : Fin n),
      π.prob x * iterKernel S_lazy m a x = π.prob a * iterKernel S_lazy m x a) ∧
    (∀ (m : ℕ) (a x : Fin n),
      ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x x (π.prob x : ℂ)) a a =
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B₁ B₂ : Operator n),
      Matrix.trace (B₁.conjTranspose * ((weightedLift S_lazy π_lazy)^[m]) B₂) =
        Matrix.trace ((((weightedLift S_lazy π_lazy)^[m]) B₁).conjTranspose * B₂)) ∧
    (∀ (m : ℕ) (a b x y : Fin n),
      ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x y (1 : ℂ)) a b =
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a b (1 : ℂ)) x y) ∧
    (∀ (m : ℕ) (B : Operator n),
      (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).conjTranspose =
        ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.conjTranspose ∧
      (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).transpose =
        ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.transpose) ∧
    (∀ f : Fin n → ℝ,
      dirichletForm S_lazy π.prob f = (α_q : ℝ) * dirichletForm S π.prob f) ∧
    S_lazy.DetailedBalanced π.prob ∧
    S_lazy.AmplitudeReversible π.prob ∧
    (∀ B₁ B₂ : Operator n,
      Matrix.trace (B₁.conjTranspose * weightedLift S_lazy π_lazy B₂) =
        Matrix.trace ((weightedLift S_lazy π_lazy B₁).conjTranspose * B₂)) ∧
    (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
      (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).IsHermitian) ∧
    (∀ a b x y : Fin n,
      ‖stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
          (Matrix.single x y (1 : ℂ)) a b -
        stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
          (Matrix.single a b (1 : ℂ)) x y‖ ≤
        (‖(sourceAmplitude π_lazy a * sourceAmplitude π_lazy b) /
            (sourceAmplitude π_lazy x * sourceAmplitude π_lazy y)‖ +
          ‖(sourceAmplitude π_lazy x * sourceAmplitude π_lazy y) /
            (sourceAmplitude π_lazy a * sourceAmplitude π_lazy b)‖) *
          (1 / (2 : ℝ) ^ (k + 2))) ∧
    CompletelyPositive (weightedMap S_lazy π_lazy) ∧
    (∀ B : Operator n,
      weightedLift S_lazy π_lazy B =
        ((1 - (α_q : ℝ) : ℝ) : ℂ) • B + ((α_q : ℝ) : ℂ) • weightedLift S π B) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lazy 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S_lazy hn_r checked a b x y - S_lazy.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hDB_lazy := detailedBalanced_lazySource (α_q : ℝ) hα0 hα1 hDB
  have hAR_lazy := amplitudeReversible_lazySource (α_q : ℝ) hα0 hα1 hAR
  have hn_r : n ≤ 2 ^ T.registerBits :=
    (compileTargets_endpoint n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k T hT).2.2.2.2.1
  have hsyn := sharedRationalAmplitudeReversibleLazyTrajectory_synthesis (R := R)
    S π hDB hAR hCP C P hC hP α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hγ0 hγ1 hstep1 hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨fun m a x => detailedBalanced_iterKernel _ π.prob hDB_lazy m a x,
    fun m a x => weightedLift_iter_diagonal_kms_symmetry
      (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hDB_lazy m a x,
    fun m B₁ B₂ => trace_conjTranspose_weightedLift_iter_mul_eq
      (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hAR_lazy m B₁ B₂,
    fun m a b x y => weightedLift_iter_single_entry_symm_of_amplitudeReversible
      (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hAR_lazy m a b x y,
    fun m B => ⟨stepKrausChannel_iterate_conjTranspose _ m B,
      stepKrausChannel_compiledStepKraus_iterate_transpose _ _ hn_r checked m B⟩,
    fun f => dirichletForm_lazySource S (α_q : ℝ) hα0 hα1 π.prob f,
    hsyn⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalMultiStepKMSAndSpectral_refresh_synthesis`
for `refreshSwapRationalCoupling3 α_q` (`swapSource3`, `swapLaw3`, `B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
unifies exact $m$-step pair survival `if x = y then 0 else (1 - α_q) ^ m`, $m$-step detailed balance
and diagonal KMS symmetry, $m$-step trace orthogonality, $m$-step Kraus `†`/transpose equivariance,
Dirichlet-variance decomposition, and `(1 / 2 : ℝ) ^ K` physical trajectory precision at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_multiStepKMS_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
      (refreshSwapRationalKernel3 α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
              (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (refreshSwapRationalCoupling3 α_q)
        (refreshSwapRationalKernel3 α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
    (∀ (m : ℕ) (a x : Fin 3),
      swapLaw3.prob x * iterKernel S_ref m a x = swapLaw3.prob a * iterKernel S_ref m x a) ∧
    (∀ (m : ℕ) (a x : Fin 3),
      ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
        ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B : Operator 3),
      Matrix.trace (((weightedLift S_ref π_ref)^[m]) B -
        (Matrix.trace B) • sourceTarget swapLaw3) = 0) ∧
    (∀ (m : ℕ) (B : Operator 3),
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).conjTranspose =
        ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.conjTranspose ∧
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).transpose =
        ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.transpose) ∧
    (∀ f : Fin 3 → ℝ,
      dirichletForm S_ref swapLaw3.prob f =
        (1 - (α_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
          (α_q : ℝ) * ∑ x : Fin 3, swapLaw3.prob x *
            (f x - ∑ y : Fin 3, swapLaw3.prob y * f y) ^ 2) ∧
    S_ref.DetailedBalanced swapLaw3.prob ∧
    (∀ a x : Fin 3,
      weightedLift S_ref π_ref (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
        weightedLift S_ref π_ref (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B : Operator 3), B.IsHermitian →
      (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).IsHermitian) ∧
    (∀ a x : Fin 3,
      ‖(swapLaw3.prob x : ℂ) *
          stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
            (Matrix.single x x (1 : ℂ)) a a -
        (swapLaw3.prob a : ℂ) *
          stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
            (Matrix.single a a (1 : ℂ)) x x‖ ≤
        (‖(swapLaw3.prob x : ℂ)‖ *
            ‖(sourceAmplitude π_ref a * sourceAmplitude π_ref a) /
              (sourceAmplitude π_ref x * sourceAmplitude π_ref x)‖ +
          ‖(swapLaw3.prob a : ℂ)‖ *
            ‖(sourceAmplitude π_ref x * sourceAmplitude π_ref x) /
              (sourceAmplitude π_ref a * sourceAmplitude π_ref a)‖) *
          (1 / (2 : ℝ) ^ (k + 2))) ∧
    CompletelyPositive (weightedMap S_ref π_ref) ∧
    (∀ x y : Fin 3, SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin 3,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalMultiStepKMSAndSpectral_refresh_synthesis (R := R)
    swapSource3 swapLaw3 detailedBalanced_swapSource3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_refreshSource_eq_pow_of_no_coalescence
      swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1 swapSource3_no_coalescence,
    hsyn⟩

/-- Concrete `Fin 3` multi-step amplitude-reversible and KMS synthesis for
`lazySwapRationalCoupling3 α_q` (`swapSource3`, `swapLaw3`):
unifies `DetailedBalanced`, `AmplitudeReversible`, `CompletelyPositive`, $m$-step detailed balance
and diagonal KMS symmetry, $m$-step Hilbert–Schmidt self-adjointness, $m$-step matrix-unit entry
symmetry, $m$-step Kraus `†`/transpose equivariance, Dirichlet-form scaling, $O(2 ^ -(k + 2))$
compiled matrix-unit symmetry approximation, and full-bank shared-register compilation. -/
theorem sharedRationalLazySwap3_multiStepReversible_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (k : ℕ) (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazySwapRationalCoupling3 α_q)
      (lazySwapRationalKernel3 α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) :
    let S_lazy := lazySource swapSource3 (α_q : ℝ) hα0 hα1
    let π_lazy := lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazySwapRationalCoupling3 α_q)
        (lazySwapRationalKernel3 α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    S_lazy.DetailedBalanced swapLaw3.prob ∧
    S_lazy.AmplitudeReversible swapLaw3.prob ∧
    CompletelyPositive (weightedMap S_lazy π_lazy) ∧
    (∀ (m : ℕ) (a x : Fin 3),
      swapLaw3.prob x * iterKernel S_lazy m a x = swapLaw3.prob a * iterKernel S_lazy m x a) ∧
    (∀ (m : ℕ) (a x : Fin 3),
      ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
    (∀ (m : ℕ) (B₁ B₂ : Operator 3),
      Matrix.trace (B₁.conjTranspose * ((weightedLift S_lazy π_lazy)^[m]) B₂) =
        Matrix.trace ((((weightedLift S_lazy π_lazy)^[m]) B₁).conjTranspose * B₂)) ∧
    (∀ (m : ℕ) (a b x y : Fin 3),
      ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x y (1 : ℂ)) a b =
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a b (1 : ℂ)) x y) ∧
    (∀ (m : ℕ) (B : Operator 3),
      (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).conjTranspose =
        ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.conjTranspose ∧
      (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).transpose =
        ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.transpose) ∧
    (∀ f : Fin 3 → ℝ,
      dirichletForm S_lazy swapLaw3.prob f =
        (α_q : ℝ) * dirichletForm swapSource3 swapLaw3.prob f) ∧
    (∀ a b x y : Fin 3,
      ‖stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
          (Matrix.single x y (1 : ℂ)) a b -
        stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
          (Matrix.single a b (1 : ℂ)) x y‖ ≤
        (‖(sourceAmplitude π_lazy a * sourceAmplitude π_lazy b) /
            (sourceAmplitude π_lazy x * sourceAmplitude π_lazy y)‖ +
          ‖(sourceAmplitude π_lazy x * sourceAmplitude π_lazy y) /
            (sourceAmplitude π_lazy a * sourceAmplitude π_lazy b)‖) *
          (1 / (2 : ℝ) ^ (k + 2))) ∧
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ a b x y : Fin 3,
      |compiledStepCoupling S_lazy hn_r checked a b x y - S_lazy.coupling a b x y| ≤
        1 / (2 : ℝ) ^ (k + 2)) := by
  dsimp only
  have hDB_lazy := detailedBalanced_lazySource (α_q : ℝ) hα0 hα1 detailedBalanced_swapSource3
  have hAR_lazy := amplitudeReversible_lazySource (α_q : ℝ) hα0 hα1 amplitudeReversible_swapSource3
  have hCP_lazy := completelyPositive_lazySource swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3
    swapSource3_completelyPositive
  have hn_r : 3 ≤ 2 ^ T.registerBits :=
    (compileTargets_endpoint 3 (lazySwapRationalCoupling3 α_q)
      (lazySwapRationalKernel3 α_q) k T hT).2.2.2.2.1
  have hfull := allStatesCompiledBank_endpoint (R := R)
    (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
    (lazySwapRationalCoupling3 α_q) (lazySwapRationalKernel3 α_q)
    (lazySwapRationalCoupling3_cast α_q hα0 hα1)
    (lazySwapRationalKernel3_cast α_q hα0 hα1)
    k T hT s q hq hs hn_s checked hchk
  dsimp only at hfull
  rcases hfull with ⟨hleg, hunitW, hunitU, hqueries, hgate, _, _, _, _⟩
  have hstep := sharedRationalStepChannel_endpoint (R := R)
    (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
    (lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3)
    (lazySwapRationalCoupling3 α_q) (lazySwapRationalKernel3 α_q)
    (lazySwapRationalCoupling3_cast α_q hα0 hα1)
    (lazySwapRationalKernel3_cast α_q hα0 hα1)
    k T hT s q hq hs hn_s checked hchk
  dsimp only at hstep
  rcases hstep with ⟨_, _, herr_blk, hcoupl⟩
  exact ⟨hDB_lazy, hAR_lazy, hCP_lazy,
    fun m a x => detailedBalanced_iterKernel _ swapLaw3.prob hDB_lazy m a x,
    fun m a x => weightedLift_iter_diagonal_kms_symmetry
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
      (lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3) hDB_lazy m a x,
    fun m B₁ B₂ => trace_conjTranspose_weightedLift_iter_mul_eq
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
      (lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3) hAR_lazy m B₁ B₂,
    fun m a b x y => weightedLift_iter_single_entry_symm_of_amplitudeReversible
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
      (lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3) hAR_lazy m a b x y,
    fun m B => ⟨stepKrausChannel_iterate_conjTranspose _ m B,
      stepKrausChannel_compiledStepKraus_iterate_transpose _ _ hn_r checked m B⟩,
    fun f => dirichletForm_lazySource swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3.prob f,
    fun a b x y => compiledStepKraus_single_entry_symm_approx
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1)
      (lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3) hAR_lazy
      (lazySwapRationalCoupling3 α_q) (lazySwapRationalKernel3 α_q)
      (lazySwapRationalCoupling3_cast α_q hα0 hα1)
      (lazySwapRationalKernel3_cast α_q hα0 hα1)
      k T hT hn_r checked hchk a b x y,
    hleg, hunitW, hunitU, hqueries, hgate, herr_blk, hcoupl⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (compiledStepCoupling_symmetric
   stepKrausChannel_compiledStepKraus_transpose
   stepKrausChannel_compiledStepKraus_iterate_transpose
   stepKrausChannel_iterate_conjTranspose
   weightedLift_iter_conjTranspose
   weightedLift_iter_transpose
   weightedLift_iter_diagonal_kms_symmetry_mul
   weightedLift_iter_single_entry_symm_of_amplitudeReversible
   iterated_channel_diagonal_kms_approx
   iterated_channel_diagonal_kms_precision_budget
   iterated_channel_single_entry_symm_approx
   iterated_channel_single_entry_symm_precision_budget
   iterated_channel_hilbertSchmidt_approx
   iterated_channel_trace_approx
   sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
   sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
   sharedRationalRefreshSwap3_multiStepKMS_synthesis
   sharedRationalLazySwap3_multiStepReversible_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (compiledStepCoupling_symmetric
   stepKrausChannel_compiledStepKraus_transpose
   stepKrausChannel_compiledStepKraus_iterate_transpose
   stepKrausChannel_iterate_conjTranspose
   weightedLift_iter_conjTranspose
   weightedLift_iter_transpose
   weightedLift_iter_diagonal_kms_symmetry_mul
   weightedLift_iter_single_entry_symm_of_amplitudeReversible
   iterated_channel_diagonal_kms_approx
   iterated_channel_diagonal_kms_precision_budget
   iterated_channel_single_entry_symm_approx
   iterated_channel_single_entry_symm_precision_budget
   iterated_channel_hilbertSchmidt_approx
   iterated_channel_trace_approx
   sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
   sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
   sharedRationalRefreshSwap3_multiStepKMS_synthesis
   sharedRationalLazySwap3_multiStepReversible_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (compiledStepCoupling_symmetric
   stepKrausChannel_compiledStepKraus_transpose
   stepKrausChannel_compiledStepKraus_iterate_transpose
   stepKrausChannel_iterate_conjTranspose
   weightedLift_iter_conjTranspose
   weightedLift_iter_transpose
   weightedLift_iter_diagonal_kms_symmetry_mul
   weightedLift_iter_single_entry_symm_of_amplitudeReversible
   iterated_channel_diagonal_kms_approx
   iterated_channel_diagonal_kms_precision_budget
   iterated_channel_single_entry_symm_approx
   iterated_channel_single_entry_symm_precision_budget
   iterated_channel_hilbertSchmidt_approx
   iterated_channel_trace_approx
   sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
   sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
   sharedRationalRefreshSwap3_multiStepKMS_synthesis
   sharedRationalLazySwap3_multiStepReversible_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (compiledStepCoupling_symmetric
   stepKrausChannel_compiledStepKraus_transpose
   stepKrausChannel_compiledStepKraus_iterate_transpose
   stepKrausChannel_iterate_conjTranspose
   weightedLift_iter_conjTranspose
   weightedLift_iter_transpose
   weightedLift_iter_diagonal_kms_symmetry_mul
   weightedLift_iter_single_entry_symm_of_amplitudeReversible
   iterated_channel_diagonal_kms_approx
   iterated_channel_diagonal_kms_precision_budget
   iterated_channel_single_entry_symm_approx
   iterated_channel_single_entry_symm_precision_budget
   iterated_channel_hilbertSchmidt_approx
   iterated_channel_trace_approx
   sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
   sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
   sharedRationalRefreshSwap3_multiStepKMS_synthesis
   sharedRationalLazySwap3_multiStepReversible_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
