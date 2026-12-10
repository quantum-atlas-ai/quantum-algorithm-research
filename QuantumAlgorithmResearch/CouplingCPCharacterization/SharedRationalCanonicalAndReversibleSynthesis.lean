import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalLazyAndRefreshTrajectorySynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDetailedBalanceAndQuantumFibreSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Canonical `Fin 3` rational tables, reversible KMS/Hilbert–Schmidt approximations, and shared-bank synthesis

This module connects the classical detailed-balance, KMS diagonal duality, and two-copy
amplitude-reversibility theory (`GeneralDetailedBalanceAndQuantumFibreSynthesis`) with the
shared-register rational compilation pipeline for lazy and Doeblin-refresh couplings
(`SharedRationalLazyAndRefreshTrajectorySynthesis`):

1. **Concrete Rational Tables for Canonical `Fin 3` Sources (`swapSource3`, `lazySource swapSource3`, `refreshSource swapSource3`)**:
   - `uniformRationalProb3`, `swapRationalCoupling3`, `swapRationalKernel3`,
     `lazySwapRationalCoupling3`, `lazySwapRationalKernel3`,
     `refreshSwapRationalCoupling3`, and `refreshSwapRationalKernel3`: explicit `ℚ`-valued tables
     on `Fin 3` together with their exact real-cast bridges (`*_cast`) to `swapLaw3`,
     `swapSource3`, `lazySource swapSource3`, and `refreshSource swapSource3 swapLaw3`.
2. **Hermitian Preservation & Approximate KMS / Hilbert–Schmidt Symmetry of Compiled Step Channels**:
   - `stepKrausChannel_conjTranspose`, `stepKrausChannel_isHermitian`, and
     `stepKrausChannel_iterate_isHermitian`: unconditional `†`-equivariance and Hermitian
     preservation of `stepKrausChannel K` and its `t`-step iterates `((stepKrausChannel K)^[t])`.
   - `stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply`,
     `stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le`,
     `compiledStepKraus_diagonal_kms_approx`, and `compiledStepKraus_single_entry_symm_approx`:
     `O(2 ^ -(k + 2))` entrywise KMS diagonal symmetry and matrix-unit symmetry approximations
     for `stepKrausChannel (compiledStepKraus ...)` under `DetailedBalanced` and
     `AmplitudeReversible`.
3. **End-to-End Reversible & Canonical Trajectory Precision Synthesis**:
   - `sharedRationalDetailedBalancedRefreshTrajectory_synthesis`,
     `sharedRationalAmplitudeReversibleLazyTrajectory_synthesis`, and
     `sharedRationalRefreshSwap3_trajectory_synthesis`.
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

/-! ## Part 1: Concrete Rational Tables for Canonical `Fin 3` Sources -/

/-- Uniform rational stationary distribution `1 / 3` on `Fin 3`. -/
def uniformRationalProb3 (_x : Fin 3) : ℚ :=
  1 / 3

/-- Rational coupling table for the 3-state uniform transposition coupling `swapSource3`. -/
def swapRationalCoupling3 (a b x y : Fin 3) : ℚ :=
  if a + x = b + y then 1 / 3 else 0

/-- Rational one-copy kernel table for `swapSource3`. -/
def swapRationalKernel3 (_a _x : Fin 3) : ℚ :=
  1 / 3

/-- Rational coupling table for `lazySource swapSource3 (α_q : ℝ) hα0 hα1`. -/
def lazySwapRationalCoupling3 (α_q : ℚ) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  lazyRationalCoupling swapRationalCoupling3 α_q

/-- Rational kernel table for `lazySource swapSource3 (α_q : ℝ) hα0 hα1`. -/
def lazySwapRationalKernel3 (α_q : ℚ) :
    Fin 3 → Fin 3 → ℚ :=
  lazyRationalKernel swapRationalKernel3 α_q

/-- Rational coupling table for `refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1`. -/
def refreshSwapRationalCoupling3 (α_q : ℚ) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  refreshRationalCoupling swapRationalCoupling3 uniformRationalProb3 α_q

/-- Rational kernel table for `refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1`. -/
def refreshSwapRationalKernel3 (α_q : ℚ) :
    Fin 3 → Fin 3 → ℚ :=
  refreshRationalKernel swapRationalKernel3 uniformRationalProb3 α_q

/-- Real-cast bridge from `uniformRationalProb3` to `swapLaw3.prob`. -/
theorem uniformRationalProb3_cast (x : Fin 3) :
    (uniformRationalProb3 x : ℝ) = swapLaw3.prob x := by
  simp [uniformRationalProb3, swapLaw3]

/-- Real-cast bridge from `swapRationalCoupling3` to `swapSource3.coupling`. -/
theorem swapRationalCoupling3_cast (a b x y : Fin 3) :
    (swapRationalCoupling3 a b x y : ℝ) = swapSource3.coupling a b x y := by
  by_cases h : a + x = b + y <;> simp [swapRationalCoupling3, swapSource3, h]

/-- Real-cast bridge from `swapRationalKernel3` to `swapSource3.kernel`. -/
theorem swapRationalKernel3_cast (a x : Fin 3) :
    (swapRationalKernel3 a x : ℝ) = swapSource3.kernel a x := by
  simp [swapRationalKernel3, swapSource3]

/-- Real-cast bridge from `lazySwapRationalCoupling3` to `lazySource swapSource3`. -/
theorem lazySwapRationalCoupling3_cast
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a b x y : Fin 3) :
    (lazySwapRationalCoupling3 α_q a b x y : ℝ) =
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1).coupling a b x y :=
  lazyRationalCoupling_cast swapSource3 swapRationalCoupling3 swapRationalCoupling3_cast
    α_q hα0 hα1 a b x y

/-- Real-cast bridge from `lazySwapRationalKernel3` to `lazySource swapSource3`. -/
theorem lazySwapRationalKernel3_cast
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a x : Fin 3) :
    (lazySwapRationalKernel3 α_q a x : ℝ) =
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1).kernel a x :=
  lazyRationalKernel_cast swapSource3 swapRationalKernel3 swapRationalKernel3_cast
    α_q hα0 hα1 a x

/-- Real-cast bridge from `refreshSwapRationalCoupling3` to `refreshSource swapSource3 swapLaw3`. -/
theorem refreshSwapRationalCoupling3_cast
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a b x y : Fin 3) :
    (refreshSwapRationalCoupling3 α_q a b x y : ℝ) =
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1).coupling a b x y :=
  refreshRationalCoupling_cast swapSource3 swapLaw3 swapRationalCoupling3 swapRationalCoupling3_cast
    uniformRationalProb3 uniformRationalProb3_cast α_q hα0 hα1 a b x y

/-- Real-cast bridge from `refreshSwapRationalKernel3` to `refreshSource swapSource3 swapLaw3`. -/
theorem refreshSwapRationalKernel3_cast
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (a x : Fin 3) :
    (refreshSwapRationalKernel3 α_q a x : ℝ) =
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1).kernel a x :=
  refreshRationalKernel_cast swapSource3 swapLaw3 swapRationalKernel3 swapRationalKernel3_cast
    uniformRationalProb3 uniformRationalProb3_cast α_q hα0 hα1 a x

/-! ## Part 2: Hermitian Preservation & Approximate KMS / Hilbert–Schmidt Symmetry -/

/-- `stepKrausChannel K` commutes with conjugate transpose (`†`) for any Kraus family `K`. -/
theorem stepKrausChannel_conjTranspose {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (stepKrausChannel K A).conjTranspose = stepKrausChannel K A.conjTranspose := by
  unfold stepKrausChannel
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- `stepKrausChannel K` preserves Hermitian matrices for any Kraus family `K`. -/
theorem stepKrausChannel_isHermitian {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (stepKrausChannel K A).IsHermitian := by
  rw [Matrix.IsHermitian, stepKrausChannel_conjTranspose, hA.eq]

/-- Every `t`-step iterate `((stepKrausChannel K)^[t])` preserves Hermitian matrices. -/
theorem stepKrausChannel_iterate_isHermitian {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) (t : ℕ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (((stepKrausChannel K)^[t]) A).IsHermitian := by
  induction t with
  | zero => exact hA
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact stepKrausChannel_isHermitian K ih

/-- Exact `(x, y)` entry of `stepKrausChannel (compiledStepKraus S π hn_r dirsOf) (Matrix.single a b 1) - weightedLift S π (Matrix.single a b 1)`. -/
theorem stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (a b x y : Fin n) :
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) (Matrix.single a b (1 : ℂ)) -
        weightedLift S π (Matrix.single a b (1 : ℂ))) x y =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) *
      ((compiledStepCoupling S hn_r dirsOf a b x y - S.coupling a b x y : ℝ) : ℂ) := by
  rw [stepKrausChannel_compiledStepKraus_sub_weightedLift_apply]
  simp [Matrix.single_apply, mul_ite, ite_and]

/-- Entrywise norm bound on `stepKrausChannel (compiledStepKraus ...) (Matrix.single a b 1) - weightedLift S π (Matrix.single a b 1)`. -/
theorem stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (a b x y : Fin n) :
    ‖(stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) -
        weightedLift S π (Matrix.single a b (1 : ℂ))) x y‖ ≤
      ‖(sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)‖ * (1 / (2 : ℝ) ^ (k + 2)) := by
  rw [stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (compiledStepCoupling_approx_coupling S C P hC hP k T hT hn_r checked hchk a b x y)
    (norm_nonneg _)

/-- Approximate diagonal KMS symmetry of `stepKrausChannel (compiledStepKraus ...)` under
classical one-copy detailed balance `S.DetailedBalanced π.prob`. -/
theorem compiledStepKraus_diagonal_kms_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (a x : Fin n) :
    ‖(π.prob x : ℂ) *
        stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x x (1 : ℂ)) a a -
      (π.prob a : ℂ) *
        stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a a (1 : ℂ)) x x‖ ≤
      (‖(π.prob x : ℂ)‖ *
          ‖(sourceAmplitude π a * sourceAmplitude π a) /
            (sourceAmplitude π x * sourceAmplitude π x)‖ +
        ‖(π.prob a : ℂ)‖ *
          ‖(sourceAmplitude π x * sourceAmplitude π x) /
            (sourceAmplitude π a * sourceAmplitude π a)‖) *
        (1 / (2 : ℝ) ^ (k + 2)) := by
  have hkms := weightedLift_diagonal_kms_symmetry_mul S π hDB a x
  have hsplit :
      (π.prob x : ℂ) *
          stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) *
          stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a a (1 : ℂ)) x x =
      (π.prob x : ℂ) *
          ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x x (1 : ℂ)) -
            weightedLift S π (Matrix.single x x (1 : ℂ))) a a) -
        (π.prob a : ℂ) *
          ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a a (1 : ℂ)) -
            weightedLift S π (Matrix.single a a (1 : ℂ))) x x) := by
    simp only [Matrix.sub_apply]
    linear_combination hkms
  rw [hsplit]
  have htri := norm_sub_le
    ((π.prob x : ℂ) *
      ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x x (1 : ℂ)) -
        weightedLift S π (Matrix.single x x (1 : ℂ))) a a))
    ((π.prob a : ℂ) *
      ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a a (1 : ℂ)) -
        weightedLift S π (Matrix.single a a (1 : ℂ))) x x))
  rw [norm_mul, norm_mul] at htri
  have h1 := mul_le_mul_of_nonneg_left
    (stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
      S π C P hC hP k T hT hn_r checked hchk x x a a)
    (norm_nonneg (π.prob x : ℂ))
  have h2 := mul_le_mul_of_nonneg_left
    (stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
      S π C P hC hP k T hT hn_r checked hchk a a x x)
    (norm_nonneg (π.prob a : ℂ))
  linarith

/-- Approximate matrix-unit entry symmetry of `stepKrausChannel (compiledStepKraus ...)` under
two-copy amplitude reversibility `S.AmplitudeReversible π.prob`. -/
theorem compiledStepKraus_single_entry_symm_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (a b x y : Fin n) :
    ‖stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x y (1 : ℂ)) a b -
        stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) x y‖ ≤
      (‖(sourceAmplitude π a * sourceAmplitude π b) /
          (sourceAmplitude π x * sourceAmplitude π y)‖ +
        ‖(sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)‖) *
        (1 / (2 : ℝ) ^ (k + 2)) := by
  have hsym := weightedLift_single_entry_symm_of_amplitudeReversible S π hAR a b x y
  have hsplit :
      stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x y (1 : ℂ)) a b -
        stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) x y =
      (stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x y (1 : ℂ)) -
        weightedLift S π (Matrix.single x y (1 : ℂ))) a b -
      (stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) -
        weightedLift S π (Matrix.single a b (1 : ℂ))) x y := by
    simp only [Matrix.sub_apply]
    linear_combination hsym
  rw [hsplit]
  have htri := norm_sub_le
    ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single x y (1 : ℂ)) -
      weightedLift S π (Matrix.single x y (1 : ℂ))) a b)
    ((stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) -
      weightedLift S π (Matrix.single a b (1 : ℂ))) x y)
  have h1 := stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
    S π C P hC hP k T hT hn_r checked hchk x y a b
  have h2 := stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
    S π C P hC hP k T hT hn_r checked hchk a b x y
  linarith

/-! ## Part 3: End-to-End Reversible & Canonical Trajectory Precision Synthesis -/

/-- End-to-end detailed-balanced refresh trajectory synthesis on the shared physical register:
combines preservation of `DetailedBalanced`, exact KMS diagonal symmetry of `weightedLift`,
`t`-step Hermitian preservation of `stepKrausChannel`, `O(2 ^ -(k + 2))` compiled KMS diagonal
symmetry approximation, and `sharedRationalRefreshTrajectoryPrecision_synthesis`. -/
theorem sharedRationalDetailedBalancedRefreshTrajectory_synthesis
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
  have hsyn := sharedRationalRefreshTrajectoryPrecision_synthesis (R := R)
    S π hCP C P π_q hC hP hπ α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨hDB_ref,
    fun a x => weightedLift_diagonal_kms_symmetry (refreshSource S π (α_q : ℝ) hα0 hα1)
      (refreshLaw S π (α_q : ℝ) hα0 hα1) hDB_ref a x,
    fun m _ hB => stepKrausChannel_iterate_isHermitian _ m hB,
    fun a x => compiledStepKraus_diagonal_kms_approx
      (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) hDB_ref
      (refreshRationalCoupling C π_q α_q) (refreshRationalKernel P π_q α_q)
      (refreshRationalCoupling_cast S π C hC π_q hπ α_q hα0 hα1)
      (refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1)
      k T hT hn_r checked hchk a x,
    hsyn⟩

/-- End-to-end amplitude-reversible lazy trajectory synthesis on the shared physical register:
combines preservation of `DetailedBalanced` and `AmplitudeReversible`, Hilbert–Schmidt
self-adjointness `trace_conjTranspose_weightedLift_mul_eq`, `t`-step Hermitian preservation of
`stepKrausChannel`, `O(2 ^ -(k + 2))` compiled matrix-unit symmetry approximation, and
`sharedRationalLazyTrajectoryPrecision_synthesis`. -/
theorem sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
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
  have hsyn := sharedRationalLazyTrajectoryPrecision_synthesis (R := R)
    S π hCP C P hC hP α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hγ0 hγ1 hstep1 hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨hDB_lazy, hAR_lazy,
    fun B₁ B₂ => trace_conjTranspose_weightedLift_mul_eq
      (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hAR_lazy B₁ B₂,
    fun m _ hB => stepKrausChannel_iterate_isHermitian _ m hB,
    fun a b x y => compiledStepKraus_single_entry_symm_approx
      (lazySource S (α_q : ℝ) hα0 hα1) (lazyLaw S (α_q : ℝ) hα0 hα1 π) hAR_lazy
      (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q)
      (lazyRationalCoupling_cast S C hC α_q hα0 hα1)
      (lazyRationalKernel_cast S P hP α_q hα0 hα1)
      k T hT hn_r checked hchk a b x y,
    hsyn⟩

/-- Concrete specialization of `sharedRationalDetailedBalancedRefreshTrajectory_synthesis` to the
3-state uniform transposition coupling `swapSource3` (`swapLaw3`, `B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
although `swapSource3` has zero off-diagonal coalescence (`PURE ≠ DENSITY`), its `α_q`-refresh
perturbation `refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1` compiled from
`refreshSwapRationalCoupling3 α_q` and `refreshSwapRationalKernel3 α_q` has exact `m`-step pair
survival `if x = y then 0 else (1 - α_q) ^ m`, satisfies detailed balance and KMS diagonal
symmetry, and converges within half trace distance `(1 / 2 : ℝ) ^ K` of `Enc (sourceTarget swapLaw3)`
at `t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_trajectory_synthesis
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
  have hsyn := sharedRationalDetailedBalancedRefreshTrajectory_synthesis (R := R)
    swapSource3 swapLaw3 detailedBalanced_swapSource3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_refreshSource_eq_pow_of_no_coalescence
      swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1 swapSource3_no_coalescence,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (uniformRationalProb3 swapRationalCoupling3 swapRationalKernel3
   lazySwapRationalCoupling3 lazySwapRationalKernel3
   refreshSwapRationalCoupling3 refreshSwapRationalKernel3
   uniformRationalProb3_cast swapRationalCoupling3_cast swapRationalKernel3_cast
   lazySwapRationalCoupling3_cast lazySwapRationalKernel3_cast
   refreshSwapRationalCoupling3_cast refreshSwapRationalKernel3_cast
   stepKrausChannel_conjTranspose stepKrausChannel_isHermitian
   stepKrausChannel_iterate_isHermitian
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
   compiledStepKraus_diagonal_kms_approx
   compiledStepKraus_single_entry_symm_approx
   sharedRationalDetailedBalancedRefreshTrajectory_synthesis
   sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
   sharedRationalRefreshSwap3_trajectory_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (uniformRationalProb3 swapRationalCoupling3 swapRationalKernel3
   lazySwapRationalCoupling3 lazySwapRationalKernel3
   refreshSwapRationalCoupling3 refreshSwapRationalKernel3
   uniformRationalProb3_cast swapRationalCoupling3_cast swapRationalKernel3_cast
   lazySwapRationalCoupling3_cast lazySwapRationalKernel3_cast
   refreshSwapRationalCoupling3_cast refreshSwapRationalKernel3_cast
   stepKrausChannel_conjTranspose stepKrausChannel_isHermitian
   stepKrausChannel_iterate_isHermitian
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
   compiledStepKraus_diagonal_kms_approx
   compiledStepKraus_single_entry_symm_approx
   sharedRationalDetailedBalancedRefreshTrajectory_synthesis
   sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
   sharedRationalRefreshSwap3_trajectory_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (uniformRationalProb3 swapRationalCoupling3 swapRationalKernel3
   lazySwapRationalCoupling3 lazySwapRationalKernel3
   refreshSwapRationalCoupling3 refreshSwapRationalKernel3
   uniformRationalProb3_cast swapRationalCoupling3_cast swapRationalKernel3_cast
   lazySwapRationalCoupling3_cast lazySwapRationalKernel3_cast
   refreshSwapRationalCoupling3_cast refreshSwapRationalKernel3_cast
   stepKrausChannel_conjTranspose stepKrausChannel_isHermitian
   stepKrausChannel_iterate_isHermitian
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
   compiledStepKraus_diagonal_kms_approx
   compiledStepKraus_single_entry_symm_approx
   sharedRationalDetailedBalancedRefreshTrajectory_synthesis
   sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
   sharedRationalRefreshSwap3_trajectory_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (uniformRationalProb3 swapRationalCoupling3 swapRationalKernel3
   lazySwapRationalCoupling3 lazySwapRationalKernel3
   refreshSwapRationalCoupling3 refreshSwapRationalKernel3
   uniformRationalProb3_cast swapRationalCoupling3_cast swapRationalKernel3_cast
   lazySwapRationalCoupling3_cast lazySwapRationalKernel3_cast
   refreshSwapRationalCoupling3_cast refreshSwapRationalKernel3_cast
   stepKrausChannel_conjTranspose stepKrausChannel_isHermitian
   stepKrausChannel_iterate_isHermitian
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply
   stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
   compiledStepKraus_diagonal_kms_approx
   compiledStepKraus_single_entry_symm_approx
   sharedRationalDetailedBalancedRefreshTrajectory_synthesis
   sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
   sharedRationalRefreshSwap3_trajectory_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
