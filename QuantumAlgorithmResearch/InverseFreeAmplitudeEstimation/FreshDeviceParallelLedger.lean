import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceArbitraryDimension
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Parallel Born-TV bounds, complete binary Helstrom readout, and query ledgers

This module completes the parallel fresh-device ledger on top of
`FreshDeviceParallel`:

1. **Sharp Parallel Born-TV Upper Bound & Finite-Perfect Obstruction**:
   Any normalized common (possibly entangled) input state on `InputIndex T × R`
   followed by any rectangular Gram-one readout `A` has complete Born TV at most
   `sqrt (1 - cos(phi - theta)^(2T))`. When `0 < cos(phi - theta)`, this is
   strictly less than `1` at every finite budget `T`.
2. **Parallel Complete Binary Helstrom Readout**:
   On the active product probe, a common known terminal unitary and complete
   rectangular Gram-one binary readout attain the four coarse Born probabilities
   `successProbability (c^T)` and `failureProbability (c^T)` for all `T : ℕ`.
3. **All-Dimensional Parallel Tensor Kernel & Slot Query Ledger**:
   Extends the parallel tensor kernel and cross-Gram identity to `Fin (3 + n)`
   for arbitrary full-space unitaries `K`, and provides the explicit `T`-query
   circuit word and slot-wise ordinary-query ledger.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallelLedger

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open FreshDeviceAttainment FreshDeviceFeedback FreshDeviceKraus
open FreshDeviceHelstrom FreshDeviceParallel
open scoped BigOperators Kronecker InnerProductSpace

/-! ## 1. Sharp Parallel Born-TV Upper Bound and Finite-Perfect Obstruction -/

private theorem inner_vec {I : Type} [Fintype I] (x y : I → ℂ) :
    inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

private theorem toLp_norm_one {I : Type} [Fintype I] [DecidableEq I]
    (x : I → ℂ) (hx : star x ⬝ᵥ x = 1) :
    ‖WithLp.toLp 2 x‖ = 1 :=
  (normalized_iff_norm_toEuclidean_fromVec x).mp ((normalized_iff_inner_self x).mpr hx)

/-- Every normalized common (possibly entangled) parallel probe and rectangular
Gram-one readout obeys the sharp parallel Born-TV bound `sqrt(1 - c^(2T))`. -/
theorem actual_parallel_isometric_born_tv
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ)
    (x : InputIndex T × R → ℂ) (hx : star x ⬝ᵥ x = 1)
    (A : Matrix J (OutputIndex T × R) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (referenceKernel R K theta T *ᵥ x)) z -
        BornProb (A *ᵥ (referenceKernel R K phi T *ᵥ x)) z| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  let u := referenceKernel R K theta T *ᵥ x
  let v := referenceKernel R K phi T *ᵥ x
  have hs := actual_parallel_same_input R K hK theta phi hc0 T x hx
  have hu : ‖WithLp.toLp 2 u‖ = 1 := toLp_norm_one u hs.1
  have hv : ‖WithLp.toLp 2 v‖ = 1 := toLp_norm_one v hs.2.1
  have hborn := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA
    (WithLp.toLp 2 u) (WithLp.toLp 2 v) hu hv
  have h_eq : star u ⬝ᵥ v = ((star u ⬝ᵥ v).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hs.2.2.1
  have hre_nonneg : 0 ≤ (star u ⬝ᵥ v).re :=
    le_trans (pow_nonneg hc0 T) hs.2.2.2
  have hnorm_inner : ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v)‖ = (star u ⬝ᵥ v).re := by
    rw [inner_vec, h_eq, Complex.norm_real, Real.norm_of_nonneg hre_nonneg, Complex.ofReal_re]
  have hoverlap : Real.cos (phi - theta) ^ T ≤
      ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v)‖ := by
    rw [hnorm_inner]
    exact hs.2.2.2
  have hsquare : (Real.cos (phi - theta) ^ T) ^ 2 ≤
      ‖inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v)‖ ^ 2 :=
    (sq_le_sq₀ (pow_nonneg hc0 T) (norm_nonneg _)).mpr hoverlap
  have hpow : (Real.cos (phi - theta) ^ T) ^ 2 = Real.cos (phi - theta) ^ (2 * T) := by
    rw [← pow_mul, Nat.mul_comm T 2]
  rw [hpow] at hsquare
  exact hborn.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsquare 1))

/-- When `0 < cos(phi - theta)`, no finite parallel budget `T`, entangled probe,
or Gram-one readout can achieve perfect discrimination. -/
theorem actual_parallel_no_finite_perfect
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 < Real.cos (phi - theta)) (T : ℕ)
    (x : InputIndex T × R → ℂ) (hx : star x ⬝ᵥ x = 1)
    (A : Matrix J (OutputIndex T × R) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (referenceKernel R K theta T *ᵥ x)) z -
        BornProb (A *ᵥ (referenceKernel R K phi T *ᵥ x)) z| < 1 := by
  have hb := actual_parallel_isometric_born_tv R J K hK theta phi hc.le T x hx A hA
  have hstrict : Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) < 1 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
    have hp := pow_pos hc (2 * T)
    nlinarith
  exact hb.trans_lt hstrict

/-! ## 2. Parallel Complete Binary Helstrom Readout Attaining `(1 ± sqrt(1 - c^(2T)))/2` -/

abbrev ParallelIndex (T : ℕ) : Type := OutputIndex T × PUnit.{1}

/-- The parallel output state on the active product probe. -/
def parallelRun (K : M3) (eta : ℝ) (T : ℕ) : ParallelIndex T → ℂ :=
  referenceKernel PUnit.{1} K eta T *ᵥ activeProbe PUnit.{1} T PUnit.unit

theorem parallelRun_pair_gram (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (T : ℕ) :
    star (parallelRun K theta T) ⬝ᵥ parallelRun K theta T = 1 ∧
      star (parallelRun K phi T) ⬝ᵥ parallelRun K phi T = 1 ∧
      star (parallelRun K theta T) ⬝ᵥ parallelRun K phi T =
        (Real.cos (phi - theta) ^ T : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [parallelRun, referenceKernel_preserves_inner PUnit.{1} K hK,
      activeProbe_normalized]
  · rw [parallelRun, referenceKernel_preserves_inner PUnit.{1} K hK,
      activeProbe_normalized]
  · exact actual_active_product_probe PUnit.{1} K hK theta phi T PUnit.unit

theorem parallelRun_zero (K : M3) (eta : ℝ) :
    parallelRun K eta 0 = Pi.single (PUnit.unit, PUnit.unit) 1 := by
  change ((1 : Matrix PUnit.{1} PUnit.{1} ℂ) ⊗ₖ (1 : Matrix PUnit.{1} PUnit.{1} ℂ)) *ᵥ
      Pi.single (PUnit.unit, PUnit.unit) 1 =
    Pi.single (PUnit.unit, PUnit.unit) 1
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]

def defaultOutputIndex : (T : ℕ) → OutputIndex T
  | 0 => PUnit.unit
  | T + 1 => (Sum.inl 0, defaultOutputIndex T)

def succTargetIndex (T : ℕ) (j : Fin 2) : ParallelIndex (T + 1) :=
  ((Sum.inl (if j = 0 then 0 else 1), defaultOutputIndex T), PUnit.unit)

theorem succTargetIndex_ne (T : ℕ) : succTargetIndex T 0 ≠ succTargetIndex T 1 := by
  intro h
  have h1 : (Sum.inl 0 : Fin 3 ⊕ Fin 3) = Sum.inl 1 :=
    congrArg (fun x : ParallelIndex (T + 1) => x.1.1) h
  have h2 : (0 : Fin 3) = 1 := Sum.inl.inj h1
  norm_num at h2

def succPlane (T : ℕ) (p q : ℝ) : ParallelIndex (T + 1) → ℂ :=
  Pi.single (succTargetIndex T 0) (p : ℂ) + Pi.single (succTargetIndex T 1) (q : ℂ)

theorem succPlane_inner (T : ℕ) (p q u v : ℝ) :
    star (succPlane T p q) ⬝ᵥ succPlane T u v = ((p * u + q * v : ℝ) : ℂ) := by
  simp [succPlane, star_add, Pi.star_single, dotProduct_add,
    succTargetIndex_ne T, (succTargetIndex_ne T).symm]

theorem succPlane_self (T : ℕ) (p q : ℝ) :
    star (succPlane T p q) ⬝ᵥ succPlane T p q = ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  rw [succPlane_inner]
  congr 1
  ring

theorem succPlane_normSq (T : ℕ) (p q : ℝ) :
    ∑ i : ParallelIndex (T + 1), ‖succPlane T p q i‖ ^ 2 = p ^ 2 + q ^ 2 := by
  have h := succPlane_self T p q
  change Qatlib.Foundations.PureStateMath.Inner (succPlane T p q) (succPlane T p q) = _ at h
  rw [Qatlib.Foundations.PureStateMath.inner_self, ← Complex.ofReal_sum] at h
  exact_mod_cast h

def succLeftTarget (r : ℝ) (T : ℕ) : ParallelIndex (T + 1) → ℂ :=
  succPlane T (FreshDeviceQubitAttainment.coeffPlus r)
    (FreshDeviceQubitAttainment.coeffMinus r)

def succRightTarget (r : ℝ) (T : ℕ) : ParallelIndex (T + 1) → ℂ :=
  succPlane T (FreshDeviceQubitAttainment.coeffMinus r)
    (FreshDeviceQubitAttainment.coeffPlus r)

theorem succTarget_pair_gram (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (T : ℕ) :
    star (succLeftTarget r T) ⬝ᵥ succLeftTarget r T = 1 ∧
      star (succRightTarget r T) ⬝ᵥ succRightTarget r T = 1 ∧
      star (succLeftTarget r T) ⬝ᵥ succRightTarget r T = (r : ℂ) := by
  have hd := FreshDeviceQubitAttainment.coefficient_data r hr0 hr1
  constructor
  · rw [succLeftTarget, succPlane_self]
    exact_mod_cast hd.1
  constructor
  · rw [succRightTarget, succPlane_self]
    have hn : FreshDeviceQubitAttainment.coeffMinus r ^ 2 +
        FreshDeviceQubitAttainment.coeffPlus r ^ 2 = 1 := by linarith [hd.1]
    exact_mod_cast hn
  · rw [succLeftTarget, succRightTarget, succPlane_inner]
    have hc : FreshDeviceQubitAttainment.coeffPlus r *
          FreshDeviceQubitAttainment.coeffMinus r +
        FreshDeviceQubitAttainment.coeffMinus r *
          FreshDeviceQubitAttainment.coeffPlus r = r := by
      nlinarith [hd.2.1]
    exact_mod_cast hc

private def columns {I : Type} (x y : I → ℂ) : Matrix I Bool ℂ :=
  fun i b => if b then y i else x i

private theorem columns_gram {I : Type} [Fintype I] (x y : I → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ)) :
    (columns x y)ᴴ * columns x y = (fun b b' : Bool => if b = b' then 1 else (r : ℂ)) := by
  ext b b'
  cases b <;> cases b'
  · exact hxx
  · exact hxy
  · change star y ⬝ᵥ x = (r : ℂ)
    rw [Matrix.star_dotProduct y x, hxy]
    simp
  · exact hyy

theorem succ_terminal_transport_exists (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    ∃ U : Matrix (ParallelIndex (T + 1)) (ParallelIndex (T + 1)) ℂ,
      U ∈ Matrix.unitaryGroup (ParallelIndex (T + 1)) ℂ ∧
      U *ᵥ parallelRun K theta (T + 1) =
        succLeftTarget (Real.cos (phi - theta) ^ (T + 1)) T ∧
      U *ᵥ parallelRun K phi (T + 1) =
        succRightTarget (Real.cos (phi - theta) ^ (T + 1)) T := by
  let r := Real.cos (phi - theta) ^ (T + 1)
  have hs := parallelRun_pair_gram K hK theta phi (T + 1)
  have hs22 : star (parallelRun K theta (T + 1)) ⬝ᵥ parallelRun K phi (T + 1) = (r : ℂ) := by
    simpa only [r, Complex.ofReal_pow] using hs.2.2
  have ht := succTarget_pair_gram r (pow_nonneg hc0 (T + 1))
    (pow_le_one₀ hc0 (Real.cos_le_one _)) T
  have hg : (columns (parallelRun K theta (T + 1)) (parallelRun K phi (T + 1)))ᴴ *
      columns (parallelRun K theta (T + 1)) (parallelRun K phi (T + 1)) =
      (columns (succLeftTarget r T) (succRightTarget r T))ᴴ *
        columns (succLeftTarget r T) (succRightTarget r T) := by
    rw [columns_gram _ _ r hs.1 hs.2.1 hs22, columns_gram _ _ r ht.1 ht.2.1 ht.2.2]
  obtain ⟨U, hU, h⟩ := gram_equal_actual_unitary_transport (ParallelIndex (T + 1)) Bool
    (columns (parallelRun K theta (T + 1)) (parallelRun K phi (T + 1)))
    (columns (succLeftTarget r T) (succRightTarget r T)) hg
  refine ⟨U, hU, ?_, ?_⟩
  · exact congrArg (fun M : Matrix (ParallelIndex (T + 1)) Bool ℂ => fun i => M i false) h
  · exact congrArg (fun M : Matrix (ParallelIndex (T + 1)) Bool ℂ => fun i => M i true) h

/-- Common known terminal unitary on `OutputIndex T × PUnit.{1}`. -/
def parallelTerminalUnitary (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    (T : ℕ) → Matrix (ParallelIndex T) (ParallelIndex T) ℂ
  | 0 => 1
  | T + 1 => Classical.choose (succ_terminal_transport_exists K hK theta phi hc0 T)

theorem parallelTerminalUnitary_unitary (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    parallelTerminalUnitary K hK theta phi hc0 T ∈
      Matrix.unitaryGroup (ParallelIndex T) ℂ := by
  cases T with
  | zero => exact (Matrix.unitaryGroup (ParallelIndex 0) ℂ).one_mem
  | succ T =>
      exact (Classical.choose_spec (succ_terminal_transport_exists K hK theta phi hc0 T)).1

theorem parallelTerminalUnitary_succ_spec (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    parallelTerminalUnitary K hK theta phi hc0 (T + 1) ∈
        Matrix.unitaryGroup (ParallelIndex (T + 1)) ℂ ∧
      parallelTerminalUnitary K hK theta phi hc0 (T + 1) *ᵥ parallelRun K theta (T + 1) =
        succLeftTarget (Real.cos (phi - theta) ^ (T + 1)) T ∧
      parallelTerminalUnitary K hK theta phi hc0 (T + 1) *ᵥ parallelRun K phi (T + 1) =
        succRightTarget (Real.cos (phi - theta) ^ (T + 1)) T :=
  Classical.choose_spec (succ_terminal_transport_exists K hK theta phi hc0 T)

def succPlusProjector (T : ℕ) : Matrix (ParallelIndex (T + 1)) (ParallelIndex (T + 1)) ℂ :=
  Matrix.diagonal (fun i => if i = succTargetIndex T 0 then 1 else 0)

def succMinusProjector (T : ℕ) : Matrix (ParallelIndex (T + 1)) (ParallelIndex (T + 1)) ℂ :=
  1 - succPlusProjector T

theorem succProjector_pair (T : ℕ) :
    (succPlusProjector T)ᴴ * succPlusProjector T +
      (succMinusProjector T)ᴴ * succMinusProjector T = 1 := by
  have hp : (succPlusProjector T)ᴴ = succPlusProjector T := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = succTargetIndex T 0 <;>
        simp [succPlusProjector, Matrix.conjTranspose_apply, hi]
    · simp [succPlusProjector, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hpp : succPlusProjector T * succPlusProjector T = succPlusProjector T := by
    rw [succPlusProjector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hm : (succMinusProjector T)ᴴ = succMinusProjector T := by
    rw [succMinusProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : succMinusProjector T * succMinusProjector T = succMinusProjector T := by
    unfold succMinusProjector
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  rw [hp, hm, hpp, hmm]
  change succPlusProjector T + (1 - succPlusProjector T) = 1
  exact add_sub_cancel (succPlusProjector T) 1

theorem succPlusProjector_plane (T : ℕ) (p q : ℝ) :
    succPlusProjector T *ᵥ succPlane T p q = succPlane T p 0 := by
  ext i
  by_cases hi : i = succTargetIndex T 0
  · subst i
    simp [succPlusProjector, Matrix.mulVec_diagonal, succPlane, succTargetIndex_ne T]
  · simp [succPlusProjector, Matrix.mulVec_diagonal, succPlane, hi]

theorem succMinusProjector_plane (T : ℕ) (p q : ℝ) :
    succMinusProjector T *ᵥ succPlane T p q = succPlane T 0 q := by
  rw [succMinusProjector, Matrix.sub_mulVec, Matrix.one_mulVec, succPlusProjector_plane]
  ext i
  simp only [succPlane, Pi.sub_apply, Pi.add_apply, Complex.ofReal_zero, Pi.single_zero,
    Pi.zero_apply, add_zero, zero_add]
  ring

/-- Complete rectangular Gram-one binary readout matrix for the parallel protocol. -/
def parallelBinaryReadoutMatrix (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    (T : ℕ) → Matrix (ParallelIndex T ⊕ ParallelIndex T) (ParallelIndex T) ℂ
  | 0 => appendFlag 1 1
  | T + 1 =>
      Matrix.fromRows
        (succPlusProjector T * parallelTerminalUnitary K hK theta phi hc0 (T + 1))
        (succMinusProjector T * parallelTerminalUnitary K hK theta phi hc0 (T + 1))

theorem parallelBinaryReadoutMatrix_gram (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (parallelBinaryReadoutMatrix K hK theta phi hc0 T)ᴴ *
      parallelBinaryReadoutMatrix K hK theta phi hc0 T = 1 := by
  cases T with
  | zero =>
      change (appendFlag (1 : Matrix (ParallelIndex 0) (ParallelIndex 0) ℂ) 1)ᴴ *
        appendFlag 1 1 = 1
      rw [appendFlag_cross, Matrix.conjTranspose_one, Matrix.mul_one, smul_add, ← add_smul]
      norm_num
  | succ T =>
      have hU : (parallelTerminalUnitary K hK theta phi hc0 (T + 1))ᴴ *
          parallelTerminalUnitary K hK theta phi hc0 (T + 1) = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          (parallelTerminalUnitary_succ_spec K hK theta phi hc0 T).1.1
      unfold parallelBinaryReadoutMatrix
      rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
      calc
        _ = (parallelTerminalUnitary K hK theta phi hc0 (T + 1))ᴴ *
            ((succPlusProjector T)ᴴ * succPlusProjector T +
              (succMinusProjector T)ᴴ * succMinusProjector T) *
            parallelTerminalUnitary K hK theta phi hc0 (T + 1) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = 1 := by rw [succProjector_pair, Matrix.mul_one, hU]

/-- Coarse binary Born mass for the parallel protocol on the active product probe. -/
def parallelBinaryBornMass (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (b : Bool) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ i : ParallelIndex T,
    ‖(parallelBinaryReadoutMatrix K hK theta phi hc0 T *ᵥ parallelRun K eta T)
      (if b then Sum.inl i else Sum.inr i)‖ ^ 2

private theorem norm_flagWeight_sq : ‖flagWeight‖ ^ 2 = (1 / 2 : ℝ) := by
  unfold flagWeight
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem appendFlag_one_apply (v : ParallelIndex 0 → ℂ) (b : Bool) (i : ParallelIndex 0) :
    (appendFlag (1 : Matrix (ParallelIndex 0) (ParallelIndex 0) ℂ) 1 *ᵥ v)
      (if b then Sum.inl i else Sum.inr i) = flagWeight * v i := by
  unfold appendFlag
  rw [Matrix.smul_mulVec, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  cases b <;> rfl

private theorem zero_born_mass (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (b : Bool) (eta : ℝ) :
    parallelBinaryBornMass K hK theta phi hc0 b eta 0 = 1 / 2 := by
  unfold parallelBinaryBornMass parallelBinaryReadoutMatrix
  have hterm (i : ParallelIndex 0) :
      ‖(appendFlag (1 : Matrix (ParallelIndex 0) (ParallelIndex 0) ℂ) 1 *ᵥ parallelRun K eta 0)
        (if b then Sum.inl i else Sum.inr i)‖ ^ 2 = 1 / 2 := by
    rw [appendFlag_one_apply, parallelRun_zero]
    rcases i with ⟨⟨⟩, ⟨⟩⟩
    change ‖flagWeight * 1‖ ^ 2 = 1 / 2
    rw [mul_one, norm_flagWeight_sq]
  simp_rw [hterm]
  change (∑ _ : PUnit.{1} × PUnit.{1}, (1 / 2 : ℝ)) = 1 / 2
  simp

/-- The parallel active product probe and complete rectangular binary readout
attain the exact parallel Helstrom curve `(1 ± sqrt(1 - c^(2T))) / 2` for all `T`. -/
theorem actual_parallel_binary_fullcurve (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    let r := Real.cos (phi - theta) ^ T
    parallelBinaryBornMass K hK theta phi hc0 true theta T = successProbability r ∧
      parallelBinaryBornMass K hK theta phi hc0 true phi T = failureProbability r ∧
      parallelBinaryBornMass K hK theta phi hc0 false theta T = failureProbability r ∧
      parallelBinaryBornMass K hK theta phi hc0 false phi T = successProbability r := by
  dsimp only
  cases T with
  | zero =>
      simp only [zero_born_mass, pow_zero, successProbability, failureProbability]
      norm_num
  | succ T =>
      let r := Real.cos (phi - theta) ^ (T + 1)
      have hd := FreshDeviceQubitAttainment.coefficient_data r
        (pow_nonneg hc0 (T + 1)) (pow_le_one₀ hc0 (Real.cos_le_one _))
      have hU := parallelTerminalUnitary_succ_spec K hK theta phi hc0 T
      simp only [parallelBinaryBornMass, parallelBinaryReadoutMatrix, Matrix.fromRows_mulVec,
        ← Matrix.mulVec_mulVec, hU.2.1, hU.2.2, Bool.false_eq_true, ↓reduceIte,
        Sum.elim_inl, Sum.elim_inr, succLeftTarget, succRightTarget,
        succPlusProjector_plane, succMinusProjector_plane, succPlane_normSq,
        zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add]
      exact ⟨hd.2.2.1, hd.2.2.2, hd.2.2.2, hd.2.2.1⟩

/-! ## 3. All-Dimensional `Fin (3 + n)` Parallel Tensor Kernel and Slot Query Ledger -/

abbrev DimInputIndex (n T : ℕ) := TensorIndex (Fin (3 + n)) T
abbrev DimOutputIndex (n T : ℕ) := TensorIndex (Fin (3 + n) ⊕ Fin (3 + n)) T

/-- All-dimensional parallel tensor kernel on `Fin (3 + n)`. -/
def dimParallelKernel (n : ℕ) (K : FreshDeviceArbitraryDimension.M n) (eta : ℝ) :
    (T : ℕ) → Matrix (DimOutputIndex n T) (DimInputIndex n T) ℂ
  | 0 => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1 => FreshDeviceArbitraryDimension.rawCoherent n K eta ⊗ₖ dimParallelKernel n K eta T

/-- All-dimensional parallel cross-Gram tensor matrix on `Fin (3 + n)`. -/
def dimParallelGram (n : ℕ) (c : ℝ) :
    (T : ℕ) → Matrix (DimInputIndex n T) (DimInputIndex n T) ℂ
  | 0 => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1 => FreshDeviceArbitraryDimension.gram n c ⊗ₖ dimParallelGram n c T

/-- Computed cross Gram of the all-dimensional parallel kernel. -/
theorem dimParallelKernel_cross (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (theta phi : ℝ) (T : ℕ) :
    (dimParallelKernel n K theta T)ᴴ * dimParallelKernel n K phi T =
      dimParallelGram n (Real.cos (phi - theta)) T := by
  induction T with
  | zero =>
      change (1 : Matrix PUnit.{1} PUnit.{1} ℂ)ᴴ * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) =
        (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
      rw [Matrix.conjTranspose_one, Matrix.mul_one]
  | succ T ih =>
      change (FreshDeviceArbitraryDimension.rawCoherent n K theta ⊗ₖ
          dimParallelKernel n K theta T)ᴴ *
          (FreshDeviceArbitraryDimension.rawCoherent n K phi ⊗ₖ
            dimParallelKernel n K phi T) =
        FreshDeviceArbitraryDimension.gram n (Real.cos (phi - theta)) ⊗ₖ
          dimParallelGram n (Real.cos (phi - theta)) T
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        FreshDeviceArbitraryDimension.rawCoherent_cross n K hK, ih]

theorem dimParallelGram_one (n T : ℕ) :
    dimParallelGram n 1 T = (1 : Matrix (DimInputIndex n T) (DimInputIndex n T) ℂ) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change FreshDeviceArbitraryDimension.gram n 1 ⊗ₖ dimParallelGram n 1 T = 1
      rw [FreshDeviceArbitraryDimension.gram_one, ih, Matrix.one_kronecker_one]

/-- The all-dimensional parallel tensor kernel is an isometry. -/
theorem dimParallelKernel_isometry (n : ℕ) (K : FreshDeviceArbitraryDimension.M n)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (T : ℕ) :
    (dimParallelKernel n K eta T)ᴴ * dimParallelKernel n K eta T = 1 := by
  rw [dimParallelKernel_cross n K hK, sub_self, Real.cos_zero, dimParallelGram_one]

/-- Single-slot circuit word for sign `s`, paying one ordinary query. -/
def parallelSlotWord (s : Bool) : Circuit (Fin 3) :=
  [Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s), Qatlib.Foundations.QueryWordCore.Circuit.Step.query, Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s)]

theorem parallelSlotWord_queryCount (s : Bool) :
    QueryCount (parallelSlotWord s) = 1 := rfl

theorem parallelSlotWord_unitary (s : Bool) :
    IsUnitaryCircuit (parallelSlotWord s) := by
  simp only [parallelSlotWord, isUnitaryCircuit_gate, isUnitaryCircuit_query,
    isUnitaryCircuit_nil]
  exact ⟨signFrame3_unitary s, signFrame3_unitary s, trivial⟩

theorem parallelSlotWord_run (K : M3) (eta : ℝ) (s : Bool) (x : Fin 3 → ℂ) :
    Run (ordinaryOracle3 K eta) (parallelSlotWord s) x = rawBranch3 K eta s *ᵥ x := by
  simp only [parallelSlotWord, Run, ApplyGate, rawBranch3, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Explicit `T`-call query word accounting for the `T` parallel sign slots. -/
def parallelHistoryWord : {T : ℕ} → History T → Circuit (Fin 3)
  | 0, _ => []
  | _ + 1, (s, history) =>
      Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s) :: Qatlib.Foundations.QueryWordCore.Circuit.Step.query :: Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame3 s) ::
        parallelHistoryWord history

theorem parallelHistoryWord_queryCount {T : ℕ} (history : History T) :
    QueryCount (parallelHistoryWord history) = T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rcases history with ⟨s, history⟩
      simp only [parallelHistoryWord, QueryCount, ih history]

theorem parallelHistoryWord_unitary {T : ℕ} (history : History T) :
    IsUnitaryCircuit (parallelHistoryWord history) := by
  induction T with
  | zero => exact isUnitaryCircuit_nil
  | succ T ih =>
      rcases history with ⟨s, history⟩
      simp only [parallelHistoryWord, isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨signFrame3_unitary s, signFrame3_unitary s, ih history⟩

/-- Tensor product of the `T` sign frames on `InputIndex T`. -/
def parallelSignFrame : (T : ℕ) → History T → Matrix (InputIndex T) (InputIndex T) ℂ
  | 0, _ => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1, (s, history) => signFrame3 s ⊗ₖ parallelSignFrame T history

/-- Tensor product of `T` ordinary oracle calls on `InputIndex T`. -/
def parallelOrdinaryOracle (K : M3) (eta : ℝ) :
    (T : ℕ) → Matrix (InputIndex T) (InputIndex T) ℂ
  | 0 => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1 => ordinaryOracle3 K eta ⊗ₖ parallelOrdinaryOracle K eta T

/-- Tensor product of `T` raw device branches on `InputIndex T`. -/
def parallelBranch (K : M3) (eta : ℝ) :
    (T : ℕ) → History T → Matrix (InputIndex T) (InputIndex T) ℂ
  | 0, _ => (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
  | T + 1, (s, history) => rawBranch3 K eta s ⊗ₖ parallelBranch K eta T history

theorem parallelSignFrame_mul_ordinaryOracle (K : M3) (eta : ℝ) :
    ∀ (T : ℕ) (history : History T),
      parallelSignFrame T history * parallelOrdinaryOracle K eta T *
          parallelSignFrame T history =
        parallelBranch K eta T history
  | 0, _ => by
      change (1 : Matrix PUnit.{1} PUnit.{1} ℂ) * (1 : Matrix PUnit.{1} PUnit.{1} ℂ) *
          (1 : Matrix PUnit.{1} PUnit.{1} ℂ) =
        (1 : Matrix PUnit.{1} PUnit.{1} ℂ)
      rw [Matrix.mul_one, Matrix.mul_one]
  | T + 1, (s, history) => by
      change (signFrame3 s ⊗ₖ parallelSignFrame T history) *
          (ordinaryOracle3 K eta ⊗ₖ parallelOrdinaryOracle K eta T) *
          (signFrame3 s ⊗ₖ parallelSignFrame T history) =
        rawBranch3 K eta s ⊗ₖ parallelBranch K eta T history
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        parallelSignFrame_mul_ordinaryOracle K eta T history]
      rfl

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallelLedger
