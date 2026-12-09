import QuantumAlgorithmResearch.DenseHistory.WireReset
import QuantumAlgorithmResearch.DenseHistory.TightBudgets
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The reset instruction now runs the real wire-measurement/X channel.
Its forgotten map equals the earlier macro reset by a theorem about actual
Kraus leaves. Preparation remains a charged call, and the observation remains
the actual local Pauli program. The dimension transport below is a value-
preserving Fin cast, not a physical permutation or an extra gate.
Trial positioning, addresses/control and preparation workspace remain separate. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix ComplexOrder

variable {O : Type*} [Fintype O] [DecidableEq O]

noncomputable def executeWireSequentialTrial (n : ℕ) (B : Operator (2 ^ n))
    (I : Instrument O (2 ^ n) (2 ^ n)) :
    List SequentialTrialInstruction → List O → (Operator (2 ^ n) →ₗ[ℂ] Operator (2 ^ n))
  | [], _ => LinearMap.id
  | .reset :: cs, records => (executeWireSequentialTrial n B I cs records).comp (wireResetMap n)
  | .prepare :: cs, records => (executeWireSequentialTrial n B I cs records).comp (conjBranch B)
  | .observe :: _, [] => 0
  | .observe :: cs, o :: records => (executeWireSequentialTrial n B I cs records).comp (I.branch o)

noncomputable def wireSequentialBranch (n : ℕ) (B : Operator (2 ^ n))
    (I : Instrument O (2 ^ n) (2 ^ n)) (N : ℕ) (ω : Fin N → O) :
    Operator (2 ^ n) →ₗ[ℂ] Operator (2 ^ n) :=
  executeWireSequentialTrial n B I (sequentialTrialProgram N) (List.ofFn ω)

/-- This equality follows from the interpreted actual reset, with no reset premise. -/
theorem execute_wire_sequential_eq (n : ℕ) (B : Operator (2 ^ n))
    (I : Instrument O (2 ^ n) (2 ^ n))
    (program : List SequentialTrialInstruction) (records : List O) :
    executeWireSequentialTrial n B I program records =
      executeSequentialTrial (wireResetZero n) B I program records := by
  have hr : wireResetMap n = resetMap (wireResetZero n) := by
    apply LinearMap.ext
    exact wire_reset_map_eq n
  induction program generalizing records with
  | nil => rfl
  | cons instruction program ih =>
    cases instruction with
    | reset => simp only [executeWireSequentialTrial, executeSequentialTrial, ih, hr]
    | prepare => simp only [executeWireSequentialTrial, executeSequentialTrial, ih]
    | observe => cases records <;> simp only [executeWireSequentialTrial, executeSequentialTrial, ih]

theorem wire_sequential_branch_eq (n : ℕ) (B : Operator (2 ^ n))
    (I : Instrument O (2 ^ n) (2 ^ n)) (N : ℕ) (ω : Fin N → O) :
    wireSequentialBranch n B I N ω = sequentialTrialBranch (wireResetZero n) B I N ω :=
  execute_wire_sequential_eq n B I _ _

theorem execute_wire_sequential_cp (n : ℕ) (B : Operator (2 ^ n))
    (I : Instrument O (2 ^ n) (2 ^ n))
    (program : List SequentialTrialInstruction) (records : List O) :
    CompletelyPositive (executeWireSequentialTrial n B I program records) := by
  rw [execute_wire_sequential_eq]
  exact execute_sequential_trial_cp _ _ _ _ _

theorem wire_sequential_trace_product (n : ℕ) (B : Operator (2 ^ n))
    (hB : B ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (I : Instrument O (2 ^ n) (2 ^ n))
    (N : ℕ) (ω : Fin N → O) (A : Operator (2 ^ n)) :
    Matrix.trace (wireSequentialBranch n B I N ω A) =
      Matrix.trace A * ∏ i, Matrix.trace (I.branch (ω i) (preparedDensity (wireResetZero n) B)) := by
  rw [wire_sequential_branch_eq]
  exact sequential_trial_trace_product _ _ hB _ _ _ _

theorem wire_sequential_probability_product (n : ℕ) (B : Operator (2 ^ n))
    (hB : B ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (I : Instrument O (2 ^ n) (2 ^ n))
    (N : ℕ) (ω : Fin N → O) (A : Operator (2 ^ n)) (hA : IsDensityOperator A) :
    (Matrix.trace (wireSequentialBranch n B I N ω A)).re =
      ∏ i, instrumentProb I (preparedDensity (wireResetZero n) B) (ω i) := by
  rw [wire_sequential_branch_eq]
  exact sequential_trial_probability_product _ _ hB _ _ _ _ hA

theorem wire_sequential_reference_product (n R : ℕ) (B : Operator (2 ^ n))
    (hB : B ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (I : Instrument O (2 ^ n) (2 ^ n))
    (N : ℕ) (ω : Fin N → O)
    (σ : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ) :
    Matrix.traceLeft (tensorLeft (wireSequentialBranch n B I N ω) σ) =
      (∏ i, Matrix.trace (I.branch (ω i) (preparedDensity (wireResetZero n) B))) • Matrix.traceLeft σ := by
  rw [wire_sequential_branch_eq]
  exact sequential_trial_reference_product _ _ hB _ _ _ _

/-- These are the actual hidden reset leaves' metadata, even for zero branches. -/
noncomputable def wireResetHiddenMeasurements (n N : ℕ)
    (κ : Fin N → Fin (observedLeafCount (wireResetProgram n))) : ℕ :=
  ∑ i, (observedLeaf 1 (wireResetProgram n) (κ i)).measurements

noncomputable def wireResetHiddenGates (n N : ℕ)
    (κ : Fin N → Fin (observedLeafCount (wireResetProgram n))) : ℕ :=
  ∑ i, (observedLeaf 1 (wireResetProgram n) (κ i)).gates

noncomputable def wireResetHiddenQueries (n N : ℕ)
    (κ : Fin N → Fin (observedLeafCount (wireResetProgram n))) : ℕ :=
  ∑ i, (observedLeaf 1 (wireResetProgram n) (κ i)).queries

theorem wire_sequential_reset_counts (n N : ℕ)
    (κ : Fin N → Fin (observedLeafCount (wireResetProgram n))) :
    wireResetHiddenMeasurements n N κ = N * n ∧
      wireResetHiddenGates n N κ ≤ N * n ∧ wireResetHiddenQueries n N κ = 0 ∧
      (sequentialTrialProgram N).count .prepare = N ∧
      (sequentialTrialProgram N).count .observe = N := by
  have hm (i : Fin N) := (wire_reset_leaf_counts n (κ i)).2.2.1
  have hg (i : Fin N) := (wire_reset_leaf_counts n (κ i)).2.2.2
  have hq (i : Fin N) := (wire_reset_leaf_counts n (κ i)).2.1
  have hs : (∑ _ : Fin N, n) = N * n := by simp
  refine ⟨?_, ?_, ?_, (sequential_program_counts N).2.1, (sequential_program_counts N).2.2.1⟩
  · simp only [wireResetHiddenMeasurements]
    simp_rw [hm]
    exact hs
  · unfold wireResetHiddenGates
    exact (Finset.sum_le_sum (fun i _ => hg i)).trans_eq hs
  · simp only [wireResetHiddenQueries]
    simp_rw [hq]
    simp

variable {m : ℕ}

/-- Only the equal dimension is cast: every numeric basis label keeps its value. -/
def chainWireDimEquiv (q : Fin (m + 1)) :
    Fin (2 ^ (m + 4)) ≃ Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) :=
  finCongr (chain_trial_dimension q).symm

theorem chain_wire_dim_value (q : Fin (m + 1)) (i : Fin (2 ^ (m + 4))) :
    (chainWireDimEquiv q i).val = i.val := rfl

def chainWireZero (q : Fin (m + 1)) :
    Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) :=
  chainWireDimEquiv q (wireResetZero (m + 4))

/-- Transport the actual wire channel, without changing any numeric label. -/
noncomputable def chainWireResetMap (q : Fin (m + 1)) :
    Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) →ₗ[ℂ]
      Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) :=
  let e := chainWireDimEquiv q
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp
    ((wireResetMap (m + 4)).comp (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap)

/-- The old macro reset is a proved normal form of this transported wire program. -/
theorem chain_wire_reset_eq (q : Fin (m + 1))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) :
    chainWireResetMap q A = resetMap (chainWireZero q) A := by
  let e := chainWireDimEquiv q
  change relabelGate e (wireResetMap (m + 4) (relabelGate e.symm A)) = _
  rw [wire_reset_map_eq, reset_map_eq, reset_map_eq]
  have ht : Matrix.trace (relabelGate e.symm A) = Matrix.trace A :=
    e.sum_comp (fun i => A i i)
  have hsmul (c : ℂ) (M : Operator (2 ^ (m + 4))) :
      relabelGate e (c • M) = c • relabelGate e M := rfl
  have hk : relabelGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (wireResetZero (m + 4)))) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (e (wireResetZero (m + 4)))) := by
    ext i j
    simp [relabelGate, outerProduct, Qatlib.Foundations.PureStateMath.Ket, Equiv.symm_apply_eq]
  rw [hsmul, ht, hk]
  rfl

theorem chain_wire_reset_reference (q : Fin (m + 1)) (R : ℕ)
    (σ : Matrix (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) × Fin R)
      (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) × Fin R) ℂ) :
    tensorLeft (chainWireResetMap q) σ =
      TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket (chainWireZero q))) (Matrix.traceLeft σ) := by
  have he : chainWireResetMap q = resetMap (chainWireZero q) := by
    apply LinearMap.ext
    exact chain_wire_reset_eq q
  rw [he]
  exact reset_reference_eq _ _

noncomputable def executeChainWireTrial (q : Fin (m + 1))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (I : Instrument O (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))
      (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) :
    List SequentialTrialInstruction → List O →
      (Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) →ₗ[ℂ]
        Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
  | [], _ => LinearMap.id
  | .reset :: cs, records => (executeChainWireTrial q B I cs records).comp (chainWireResetMap q)
  | .prepare :: cs, records => (executeChainWireTrial q B I cs records).comp (conjBranch B)
  | .observe :: _, [] => 0
  | .observe :: cs, o :: records => (executeChainWireTrial q B I cs records).comp (I.branch o)

theorem execute_chain_wire_eq (q : Fin (m + 1))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (I : Instrument O (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))
      (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (program : List SequentialTrialInstruction) (records : List O) :
    executeChainWireTrial q B I program records =
      executeSequentialTrial (chainWireZero q) B I program records := by
  have hr : chainWireResetMap q = resetMap (chainWireZero q) := by
    apply LinearMap.ext
    exact chain_wire_reset_eq q
  induction program generalizing records with
  | nil => rfl
  | cons instruction program ih =>
    cases instruction with
    | reset => simp only [executeChainWireTrial, executeSequentialTrial, ih, hr]
    | prepare => simp only [executeChainWireTrial, executeSequentialTrial, ih]
    | observe => cases records <;> simp only [executeChainWireTrial, executeSequentialTrial, ih]

noncomputable def chainWireSequentialBranch (q : Fin (m + 1))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (I : Instrument O (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))
      (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (N : ℕ) (ω : Fin N → O) :
    Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) →ₗ[ℂ]
      Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) :=
  executeChainWireTrial q B I (sequentialTrialProgram N) (List.ofFn ω)

theorem chain_wire_sequential_reference (q : Fin (m + 1)) (R : ℕ)
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (I : Instrument O (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))
      (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (N : ℕ) (ω : Fin N → O)
    (σ : Matrix (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) × Fin R)
      (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))) × Fin R) ℂ) :
    Matrix.traceLeft (tensorLeft (chainWireSequentialBranch q B I N ω) σ) =
      (∏ i, Matrix.trace (I.branch (ω i) (preparedDensity (chainWireZero q) B))) •
        Matrix.traceLeft σ := by
  unfold chainWireSequentialBranch
  rw [execute_chain_wire_eq]
  exact sequential_trial_reference_product _ _ hB _ _ _ _

noncomputable def chainWirePauliMass (q : Fin (m + 1))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (L M : ℕ)
    (ω : Fin M → Fin L → Bool × (Bool × (Bool × Bool)))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) : ℝ :=
  (Matrix.trace (executeChainWireTrial q B localPauliTrialInstrument
    (sequentialTrialProgram (M * L)) (List.ofFn (groupedTrialRecords L M ω)) A)).re

theorem chain_wire_pauli_mass_eq (q : Fin (m + 1))
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (L M : ℕ)
    (ω : Fin M → Fin L → Bool × (Bool × (Bool × Bool)))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) :
    chainWirePauliMass q B L M ω A = sequentialPauliMass (chainWireZero q) B L M ω A := by
  unfold chainWirePauliMass
  rw [execute_chain_wire_eq]
  rfl

/-- The physical wire-reset program, the same cached output and tight sample
budgets estimate the original full-chain integral to the requested epsilon. -/
theorem wire_chain_sequential_epsilon (q : Fin (m + 1))
    (h : Fin (m + 3) → ℚ) (J : Fin (m + 2) → ℚ)
    (ψ φ : Qatlib.Foundations.PureStateMath.QState (Reg (m + 3))) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hφ : Qatlib.Foundations.PureStateMath.Normalized φ)
    (B : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q))))
    (hB : B ∈ Matrix.unitaryGroup (Fin (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) ℂ)
    (hprepare : ApplyGate B (Qatlib.Foundations.PureStateMath.Ket (chainWireZero q)) = trialInput (relabelState (chainRegroup q) φ))
    (A : Operator (Fintype.card (TrialSpace (Bool × Bool) (ChainEnv q)))) (hA : IsDensityOperator A)
    (T ε η : ℚ) (hcheck : checkLocalFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) = true)
    (hε : 0 < ε) (hη : 0 < η)
    (hfidelity : Real.sqrt (1 - ‖Qatlib.Foundations.PureStateMath.Inner ψ φ‖ ^ 2) ≤ (ε : ℝ) /
      (16 * (min |(T : ℝ)|
        (1 / (localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ) : ℝ)) + (ε : ℝ) / 4))) :
    let Δ := localFieldGap (h (centerSite q)) (J q.castSucc) (J q.succ)
    (∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (tightGroupCount η) → Fin (tightGroupSize T Δ (ε / 8) ε) →
          Bool × (Bool × (Bool × Bool)) =>
        (ε : ℝ) < |(tightChainEstimate q h J T (ε / 8) ε η ω : ℝ) -
          chainIntegral q (fun i => (h i : ℝ)) (fun e => (J e : ℝ)) ψ (T : ℝ)|),
      chainWirePauliMass q B (tightGroupSize T Δ (ε / 8) ε) (tightGroupCount η) ω A) ≤ (η : ℝ) := by
  dsimp only
  simp_rw [chain_wire_pauli_mass_eq]
  exact tight_sequential_chain_epsilon q h J ψ φ hψ hφ (chainWireZero q) B hB hprepare
    A hA T ε η hcheck hε hη hfidelity

end QuantumAlgorithmResearch.DenseHistory
