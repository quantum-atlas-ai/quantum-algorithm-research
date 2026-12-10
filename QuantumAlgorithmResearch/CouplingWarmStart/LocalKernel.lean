import QuantumAlgorithmResearch.CouplingWarmStart.GrandCoupling
import QuantumAlgorithmResearch.CouplingWarmStart.LocalSource
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The same encoded coupling lift is the physical local SWAP channel

Frozen contract `SW-LOCAL-KERNEL`: a given equivalence
`e : Fin N ≃ LocalState F B` only renames matrix coordinates. Pull back the
actual positive local stationary weights and the actual shared-coin classical
maps along `e`, and form their pair kernel using `grandKernel`. The existing
`couplingLift` of that kernel is proved equal, on every complex matrix input,
to preparation of the local environment, conditional SWAP, and discarding the
environment. The source-Kraus equality is proved rather than assumed.

The equivalence is a mathematical transport, not an executable rank/unrank
oracle. No claim is made about obtaining `e` efficiently, enumerating a graph's
independent sets, graph addressing, circuit gate counts, or finite-bit control.
This closes the Fin-indexed-kernel/local-physical-semantics interface only.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder

variable {N : ℕ} {F B : Type} [Fintype F] [Fintype B]
  [DecidableEq F] [DecidableEq B]

/-- Pull back the actual local weights through a given mathematical relabeling. -/
def localEncodedWeight (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) : Fin N → ℝ :=
  fun i => localStationaryWeight p wF wB (e i)

/-- The same classical update, expressed in the finite numeric state labels. -/
def localEncodedUpdate (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (b : Fin 2) (i : Fin N) : Fin N :=
  e.symm (localClassicalUpdate b (e i))

/-- The actual shared-coin pair kernel, not a supplied channel certificate. -/
noncomputable def localEncodedCoupling (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (p : ℝ) :
    CouplingMatrix N :=
  grandKernel (localBitProbability p) (localEncodedUpdate e)

omit [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B] in
/-- Positivity needed by the original stationary-ratio model is inherited. -/
theorem localEncodedWeight_pos (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (i : Fin N) :
    0 < localEncodedWeight e p wF wB i :=
  localStationaryWeight_pos p wF wB hp hp1 hwF hwB (e i)

omit [DecidableEq F] [DecidableEq B] in
/-- Relabeling does not silently add a mass-normalization assumption. -/
theorem localEncodedWeight_sum (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) :
    (∑ i : Fin N, localEncodedWeight e p wF wB i) = (∑ z, wF z) + ∑ z, wB z := by
  unfold localEncodedWeight
  rw [e.sum_comp, localStationaryWeight_mass]

omit [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B] in
/-- The encoded pair kernel is genuinely stochastic. -/
theorem localEncodedCoupling_column_stochastic (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    localEncodedCoupling e p ∈ Matrix.colStochastic ℝ (PairState N) :=
  grandKernel_column_stochastic (localBitProbability p) (localEncodedUpdate e)
    (fun b => (localBitProbability_pos p hp hp1 b).le) (localBitProbability_sum p)

omit [Fintype F] [Fintype B] in
/-- The original adjoint source Kraus entries commute with the actual relabeling. -/
theorem sourceGrandKraus_localEncoded_eq (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (b : Fin 2) :
    sourceGrandKraus (localEncodedWeight e p wF wB) (localBitProbability p)
        (localEncodedUpdate e) b = (localSourceKraus p wF wB b).submatrix e e := by
  ext i j
  simp only [sourceGrandKraus, localEncodedWeight, localEncodedUpdate,
    stationaryAmplitude, localSourceKraus, Matrix.submatrix_apply, Equiv.eq_symm_apply]

omit [DecidableEq F] [DecidableEq B] in
/-- Relabel a full Kraus conjugation, including every off-diagonal input. -/
private theorem local_conj_submatrix (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (K : Matrix (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) ℂ) (A : Operator N) :
    conjBranch (K.submatrix e e) A =
      (MatrixMap.conj K (A.submatrix e.symm e.symm)).submatrix e e := by
  change K.submatrix e e * A * (K.submatrix e e)ᴴ =
    (K * A.submatrix e.symm e.symm * Kᴴ).submatrix e e
  have hA : (A.submatrix e.symm e.symm).submatrix e e = A := by
    ext i j
    simp
  calc
    K.submatrix e e * A * (K.submatrix e e)ᴴ =
        K.submatrix e e * (A.submatrix e.symm e.symm).submatrix e e *
          Kᴴ.submatrix e e := by rw [hA, Matrix.conjTranspose_submatrix]
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- The original encoded lift equals the actual local source map on all matrices. -/
theorem localEncodedLift_eq_localSourceMap (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (A : Operator N) :
    couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p) A =
      (localSourceMap p wF wB (A.submatrix e.symm e.symm)).submatrix e e := by
  rw [localEncodedCoupling, couplingLift_grandKernel_eq_kraus _ _ _
    (fun b => (localBitProbability_pos p hp hp1 b).le)]
  simp only [LinearMap.sum_apply]
  simp_rw [sourceGrandKraus_localEncoded_eq, local_conj_submatrix]
  rw [localSourceMap, MatrixMap.of_kraus_eq_sum_conj]
  ext i j
  simp only [LinearMap.sum_apply, Matrix.sum_apply, Matrix.submatrix_apply]

/-- Exact equality with the physical SWAP channel, with no source-equality hypothesis. -/
theorem localEncodedLift_eq_localSwapMap (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (A : Operator N) :
    couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p) A =
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) (A.submatrix e.symm e.symm)).submatrix e e := by
  rw [localEncodedLift_eq_localSourceMap e p wF wB hp hp1,
    localSourceMap_eq_localSwapMap p wF wB hp hp1 hwF hwB]

omit [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B] in
/-- CP is derived from the same explicit random maps, not furnished as an input field. -/
theorem localEncodedLift_completelyPositive (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1) :
    CompletelyPositive
      (couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p)) :=
  grandKernel_lift_completelyPositive _ _ _
    (fun b => (localBitProbability_pos p hp hp1 b).le)

private theorem local_trace_submatrix {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (A : Matrix J J ℂ) : Matrix.trace (A.submatrix e e) = Matrix.trace A := by
  simpa only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply] using
    e.sum_comp (fun i => A i i)

/-- TP follows from the proved physical channel and trace-preserving relabeling. -/
theorem localEncodedLift_tracePreserving (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) :
    TracePreserving
      (couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p)) := by
  intro A
  rw [localEncodedLift_eq_localSwapMap e p wF wB hp hp1 hwF hwB,
    local_trace_submatrix]
  rw [Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap_tracePreserving (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p)
    (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment_normalized p hp.le hp1.le), local_trace_submatrix]

/-- The Fin-indexed source lift has the full prepare-SWAP-discard semantics. -/
theorem localEncodedLift_physical (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (A : Operator N) :
    couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p) A =
      (Matrix.traceRight
        ((Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p)) *
          A.submatrix e.symm e.symm *
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p))ᴴ)).submatrix e e := by
  rw [localEncodedLift_eq_localSourceMap e p wF wB hp hp1]
  rw [(localSourceMap_physical_consumer p wF wB hp hp1 hwF hwB).2.2]

/-- Package only the actual map and its derived CP/TP legality. -/
noncomputable def localEncodedChannel (e : Fin N ≃ Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B)
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) : QuantumChannel N N where
  map := couplingLift (localEncodedWeight e p wF wB) (localEncodedCoupling e p)
  completelyPositive := localEncodedLift_completelyPositive e p wF wB hp hp1
  tracePreserving := localEncodedLift_tracePreserving e p wF wB hp hp1 hwF hwB

end QuantumAlgorithmResearch.CouplingWarmStart
