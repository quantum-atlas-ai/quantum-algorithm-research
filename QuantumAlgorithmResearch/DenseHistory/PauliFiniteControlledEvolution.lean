import QuantumAlgorithmResearch.DenseHistory.TaylorKnownExtraction
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlWhole
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Paid external control of the actual extracted rational-input Pauli evolution.
The original packet, kappa, source preparation and internal precision s are
unchanged. The controller adds a real outer wire and one real clean AND bit.

The compiler estimate holds on arbitrary outer+old physical states. The
originalCut evolution estimate holds on the actual old embedding F only:
the final input is J times the coherent pair (F psi_false, F psi_true), and
the ideal output is J times (F psi_false, F exp(-iTH) psi_true). No assertion
of ideal evolution on dirty old workspace is made. The new AND bit is restored
exactly relative to the actual reference word, not reset between operations.

The output error is the sum of the original 2^-s budget and the actual
4*rotationCount/2^b control budget. The optional b selector keeps s unchanged
and gives total at most 2^-s+2^-(s+1), not 2^-s. A further external environment
tensor-extension is not proved in this bounded consumer. No AE or fixed-gate
alphabet result is supplied. The accurate entry point explicitly uses base
precision s+1, including its corresponding packet and kappa, to reserve
enough error budget for a complete controlled output bound of 2^-s.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution

open Matrix TaylorFiniteInstructions
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- An arbitrary coherent outer+register state, including branch entanglement. -/
def pairState {I : Type*} (v0 v1 : Qatlib.Foundations.PureStateMath.QState I) : Qatlib.Foundations.PureStateMath.QState (Bool × I) :=
  fun x => if x.1 then v1 x.2 else v0 x.2

private theorem pair_norm_sq {I : Type*} [Fintype I] (v0 v1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (pairState v0 v1)‖ ^ 2 =
      ‖toEuclidean_fromVec v0‖ ^ 2 + ‖toEuclidean_fromVec v1‖ ^ 2 := by
  simp only [norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type,
    Fintype.sum_bool, pairState, Bool.false_eq_true, if_false, if_true]
  exact add_comm _ _

private theorem true_branch_norm_le {I : Type*} [Fintype I] (v0 v1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec v1‖ ≤ ‖toEuclidean_fromVec (pairState v0 v1)‖ := by
  have hh := pair_norm_sq v0 v1
  have hn0 := norm_nonneg (toEuclidean_fromVec v0)
  have hn1 := norm_nonneg (toEuclidean_fromVec v1)
  have hn := norm_nonneg (toEuclidean_fromVec (pairState v0 v1))
  nlinarith [sq_nonneg ‖toEuclidean_fromVec v0‖]

private theorem pair_same_false_difference_norm {I : Type*} [Fintype I]
    (v0 v1 w1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (pairState v0 v1 - pairState v0 w1)‖ =
      ‖toEuclidean_fromVec (v1 - w1)‖ := by
  have he : pairState v0 v1 - pairState v0 w1 = pairState 0 (v1 - w1) := by
    funext x
    rcases x with ⟨c, i⟩
    cases c <;> simp [pairState]
  rw [he]
  have hh := pair_norm_sq (0 : Qatlib.Foundations.PureStateMath.QState I) (v1 - w1)
  have hz : toEuclidean_fromVec (0 : Qatlib.Foundations.PureStateMath.QState I) = 0 := rfl
  rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hh
  nlinarith [norm_nonneg (toEuclidean_fromVec (pairState 0 (v1 - w1))),
    norm_nonneg (toEuclidean_fromVec (v1 - w1))]

/-- Physical reader for the same arbitrary outer+old coherent state. -/
noncomputable def outerPair (N : ℕ) (v0 v1 : Qatlib.Foundations.PureStateMath.QState (Reg N)) : Qatlib.Foundations.PureStateMath.QState (Reg (N + 1)) :=
  relabelState (FinitePauliControlPrefix.readEquiv N).symm (pairState v0 v1)

private theorem outerPair_difference_norm (N : ℕ) (v0 v1 w1 : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ‖toEuclidean_fromVec (outerPair N v0 v1 - outerPair N v0 w1)‖ =
      ‖toEuclidean_fromVec (v1 - w1)‖ := by
  change ‖toEuclidean_fromVec (relabelState (FinitePauliControlPrefix.readEquiv N).symm
    (pairState v0 v1 - pairState v0 w1))‖ = _
  rw [norm_toEuclidean_relabelState, pair_same_false_difference_norm]

private theorem controlOracle_pair {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (v0 v1 : Qatlib.Foundations.PureStateMath.QState I) :
    ApplyGate (controlOracle U) (pairState v0 v1) = pairState v0 (U *ᵥ v1) := by
  funext x
  rcases x with ⟨c, i⟩
  cases c <;> simp [ApplyGate, Matrix.mulVec, dotProduct, controlOracle,
    Qatlib.Concepts.BlockEncoding.LCU.select, pairState, Fintype.sum_prod_type, Matrix.one_apply]

private theorem controlLift_outerPair (N : ℕ) (U : Matrix (Reg N) (Reg N) ℂ)
    (v0 v1 : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    FiniteKnownControlReference.controlLift N U *ᵥ outerPair N v0 v1 =
      outerPair N v0 (U *ᵥ v1) := by
  have hh := FiniteKnownControlReference.controlLift_run_joint N U (pairState v0 v1)
  rw [controlOracle_pair] at hh
  exact hh

private theorem outerPair_embedding_norm {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (F : Matrix (Reg N) I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1))‖ =
      ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  rw [outerPair, norm_toEuclidean_relabelState]
  have hh := pair_norm_sq (F *ᵥ ψ0) (F *ᵥ ψ1)
  rw [isometry_mulVec_norm hF, isometry_mulVec_norm hF] at hh
  rw [← pair_norm_sq ψ0 ψ1] at hh
  nlinarith [norm_nonneg (toEuclidean_fromVec (pairState (F *ᵥ ψ0) (F *ᵥ ψ1))),
    norm_nonneg (toEuclidean_fromVec (pairState ψ0 ψ1))]

private theorem wrapped_triangle {I : Type*} [Fintype I] (u v w : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (u - w)‖ ≤
      ‖toEuclidean_fromVec (u - v)‖ + ‖toEuclidean_fromVec (v - w)‖ := by
  have he : u - w = (u - v) + (v - w) := by abel
  rw [he]
  exact norm_add_le (toEuclidean_fromVec (u - v)) (toEuclidean_fromVec (v - w))

private theorem wrapped_sub_rev {I : Type*} [Fintype I] (v w : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (v - w)‖ = ‖toEuclidean_fromVec (w - v)‖ := by
  change ‖toEuclidean_fromVec v - toEuclidean_fromVec w‖ =
    ‖toEuclidean_fromVec w - toEuclidean_fromVec v‖
  exact norm_sub_rev _ _

/-- A proved full-output unitary implementation error also controls its
literal inverse on the same F. No exact reset of old work is needed. -/
theorem inverse_old_error {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (E : Matrix H H ℂ) (F : Matrix H I ℂ)
    (U : Matrix I I ℂ) (hE : E ∈ Matrix.unitaryGroup H ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) (ε : ℝ)
    (hOld : ∀ ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec (E *ᵥ (F *ᵥ ψ) - F *ᵥ (U *ᵥ ψ))‖ ≤ ε * ‖toEuclidean_fromVec ψ‖)
    (ψ : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec (Eᴴ *ᵥ (F *ᵥ ψ) - F *ᵥ (Uᴴ *ᵥ ψ))‖ ≤
      ε * ‖toEuclidean_fromVec ψ‖ := by
  have hEi : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Eᴴ := by
    simpa only [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, Matrix.conjTranspose_conjTranspose,
      Matrix.star_eq_conjTranspose] using hE.2
  have hUi : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Uᴴ := by
    simpa only [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry, Matrix.conjTranspose_conjTranspose,
      Matrix.star_eq_conjTranspose] using hU.2
  have hu : U *ᵥ (Uᴴ *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, show U * Uᴴ = 1 from hU.2, Matrix.one_mulVec]
  have he := hOld (Uᴴ *ᵥ ψ)
  rw [hu] at he
  have hh := isometry_mulVec_norm hEi
    (E *ᵥ (F *ᵥ (Uᴴ *ᵥ ψ)) - F *ᵥ ψ)
  have hv : Eᴴ *ᵥ (E *ᵥ (F *ᵥ (Uᴴ *ᵥ ψ)) - F *ᵥ ψ) =
      F *ᵥ (Uᴴ *ᵥ ψ) - Eᴴ *ᵥ (F *ᵥ ψ) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      show Eᴴ * E = 1 from hE.1, Matrix.one_mulVec]
  rw [hv] at hh
  calc
    _ = ‖toEuclidean_fromVec (F *ᵥ (Uᴴ *ᵥ ψ) - Eᴴ *ᵥ (F *ᵥ ψ))‖ := wrapped_sub_rev _ _
    _ = ‖toEuclidean_fromVec (E *ᵥ (F *ᵥ (Uᴴ *ᵥ ψ)) - F *ᵥ ψ)‖ := hh
    _ ≤ ε * ‖toEuclidean_fromVec (Uᴴ *ᵥ ψ)‖ := he
    _ = _ := by rw [isometry_mulVec_norm hUi]

/-- Composition algebra used below only with the actual proved Pauli F,
actual finite word and actual originalCut error theorem. -/
theorem controlled_error_of_old_error {N : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) (F : Matrix (Reg N) I ℂ)
    (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (U : Matrix I I ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hOld : ∀ ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec (FiniteKnownControlWord.matrix word *ᵥ (F *ᵥ ψ) - F *ᵥ (U *ᵥ ψ))‖ ≤
        ε * ‖toEuclidean_fromVec ψ‖) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (FiniteKnownControlWord.controlWord word b) *ᵥ
          (FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1)) -
        FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤
      (ε + 4 * (FiniteKnownControlWhole.rotationCount word : ℝ) / (2 : ℝ) ^ b) *
        ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  let ξ := outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1)
  let η := FiniteKnownControlReference.controlLift N (FiniteKnownControlWord.matrix word) *ᵥ ξ
  have hc := FiniteKnownControlWhole.controlWord_output_error word b hw ξ
  rw [outerPair_embedding_norm (N := N) F hF ψ0 ψ1] at hc
  have hb : ‖toEuclidean_fromVec
      (FiniteKnownControlWord.cleanFrame N *ᵥ η -
        FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤
      ε * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
    rw [← Matrix.mulVec_sub,
      isometry_mulVec_norm (FiniteKnownControlWord.cleanFrame_isometry N)]
    change ‖toEuclidean_fromVec
      (FiniteKnownControlReference.controlLift N (FiniteKnownControlWord.matrix word) *ᵥ
        outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1) -
        outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤ _
    rw [controlLift_outerPair, outerPair_difference_norm]
    exact (hOld ψ1).trans (mul_le_mul_of_nonneg_left (true_branch_norm_le ψ0 ψ1) hε)
  calc
    _ ≤ ‖toEuclidean_fromVec
          (FiniteKnownControlWord.matrix (FiniteKnownControlWord.controlWord word b) *ᵥ
              (FiniteKnownControlWord.cleanFrame N *ᵥ ξ) -
            FiniteKnownControlWord.cleanFrame N *ᵥ η)‖ +
        ‖toEuclidean_fromVec
          (FiniteKnownControlWord.cleanFrame N *ᵥ η -
            FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ :=
      wrapped_triangle _ _ _
    _ ≤ (4 * (FiniteKnownControlWhole.rotationCount word : ℝ) / (2 : ℝ) ^ b) *
          ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ +
        ε * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := add_le_add hc hb
    _ = _ := by ring

theorem inverse_controlled_error_of_old_error {N : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (word : List (Instruction N)) (b : ℕ)
    (hw : reflectionLegal (word.map interpret)) (F : Matrix (Reg N) I ℂ)
    (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (U : Matrix I I ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hOld : ∀ ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec ((FiniteKnownControlWord.matrix word)ᴴ *ᵥ (F *ᵥ ψ) - F *ᵥ (U *ᵥ ψ))‖ ≤
        ε * ‖toEuclidean_fromVec ψ‖) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.controlWord word b)) *ᵥ
          (FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1)) -
        FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤
      (ε + 4 * (FiniteKnownControlWhole.rotationCount word : ℝ) / (2 : ℝ) ^ b) *
        ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  let ξ := outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1)
  let η := FiniteKnownControlReference.controlLift N ((FiniteKnownControlWord.matrix word)ᴴ) *ᵥ ξ
  have hc := FiniteKnownControlWhole.controlWord_inverse_output_error word b hw ξ
  rw [outerPair_embedding_norm (N := N) F hF ψ0 ψ1] at hc
  have hb : ‖toEuclidean_fromVec
      (FiniteKnownControlWord.cleanFrame N *ᵥ η -
        FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤
      ε * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
    rw [← Matrix.mulVec_sub,
      isometry_mulVec_norm (FiniteKnownControlWord.cleanFrame_isometry N)]
    change ‖toEuclidean_fromVec
      (FiniteKnownControlReference.controlLift N ((FiniteKnownControlWord.matrix word)ᴴ) *ᵥ
        outerPair N (F *ᵥ ψ0) (F *ᵥ ψ1) -
        outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ ≤ _
    rw [controlLift_outerPair, outerPair_difference_norm]
    exact (hOld ψ1).trans (mul_le_mul_of_nonneg_left (true_branch_norm_le ψ0 ψ1) hε)
  calc
    _ ≤ ‖toEuclidean_fromVec
          (FiniteKnownControlWord.matrix (wordAdjoint (FiniteKnownControlWord.controlWord word b)) *ᵥ
              (FiniteKnownControlWord.cleanFrame N *ᵥ ξ) -
            FiniteKnownControlWord.cleanFrame N *ᵥ η)‖ +
        ‖toEuclidean_fromVec
          (FiniteKnownControlWord.cleanFrame N *ᵥ η -
            FiniteKnownControlWord.cleanFrame N *ᵥ outerPair N (F *ᵥ ψ0) (F *ᵥ (U *ᵥ ψ1)))‖ :=
      wrapped_triangle _ _ _
    _ ≤ (4 * (FiniteKnownControlWhole.rotationCount word : ℝ) / (2 : ℝ) ^ b) *
          ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ +
        ε * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := add_le_add hc hb
    _ = _ := by ring

abbrev oldWidth (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :=
  PauliFiniteInputEvolution.wireCount n R hRn T s h J

def oldInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s h J)) :=
  TaylorKnownExtraction.pauliInstructions n R hRn T s h J

/-- No changed packet, kappa, source precision or internal s. -/
def instructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s h J + 2)) :=
  FiniteKnownControlWord.controlWord (oldInstructions n R hRn T s h J) b

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ) :
    List (Instruction (oldWidth n R hRn T s h J + 2)) :=
  wordAdjoint (instructions n R hRn T s b h J)

noncomputable def oldFrame (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    Matrix (Reg (oldWidth n R hRn T s h J)) (Reg n) ℂ :=
  PauliFiniteInputEvolution.embeddingFrame (PauliFiniteInputEvolution.dataPacket n R hRn T s h J)
    T (s + 1)

theorem oldFrame_isometry (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (oldFrame n R hRn T s h J) :=
  PauliFiniteInputEvolution.embeddingFrame_isometry _ _ _

theorem oldFrame_mulVec (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    oldFrame n R hRn T s h J *ᵥ ψ = PauliFiniteInputEvolution.embedState n R hRn T s h J ψ :=
  PauliFiniteInputEvolution.embeddingFrame_mulVec _ _ _ ψ

noncomputable def target (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) : Matrix (Reg n) (Reg n) ℂ :=
  hamiltonianEvolution (PauliSourceBudget.originalCut n R h J) (T : ℝ)

theorem target_unitary (n R : ℕ) (T : ℚ) (h J : ℕ → ℚ) :
    target n R T h J ∈ Matrix.unitaryGroup (Reg n) ℂ :=
  hamiltonianEvolution_unitary (PauliFiniteInputEvolution.originalCut_hermitian n R h J) (T : ℝ)

private theorem actual_old_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (oldInstructions n R hRn T s h J) *ᵥ
          (oldFrame n R hRn T s h J *ᵥ ψ) -
        oldFrame n R hRn T s h J *ᵥ (target n R T h J *ᵥ ψ))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec ψ‖ := by
  simpa only [FiniteKnownControlWord.matrix, oldInstructions, oldFrame_mulVec, target] using
    TaylorKnownExtraction.pauli_original_hamiltonian_consumer n R hRn T s h J ψ

/-- The complete actual initialization, including the same original F and
the real new AND scratch. The outer amplitudes need not factor from data. -/
noncomputable def inputState (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n R hRn T s h J + 2)) :=
  FiniteKnownControlWord.cleanFrame (oldWidth n R hRn T s h J) *ᵥ
    outerPair (oldWidth n R hRn T s h J)
      (oldFrame n R hRn T s h J *ᵥ ψ0) (oldFrame n R hRn T s h J *ᵥ ψ1)

theorem inputState_norm (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ) (h J : ℕ → ℚ)
    (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec (inputState n R hRn T s h J ψ0 ψ1)‖ =
      ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  rw [inputState, isometry_mulVec_norm (FiniteKnownControlWord.cleanFrame_isometry _)]
  exact outerPair_embedding_norm (oldFrame n R hRn T s h J)
    (oldFrame_isometry n R hRn T s h J) ψ0 ψ1

theorem resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((instructions n R hRn T s b h J).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn T s b h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((instructions n R hRn T s b h J).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := FiniteKnownControlWhole.physical_resources (oldInstructions n R hRn T s h J) b
  simpa only [instructions, oldInstructions, TaylorKnownExtraction.pauli_length] using hh

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ) (h J : ℕ → ℚ) :
    reflectionLegal ((inverseInstructions n R hRn T s b h J).map interpret) ∧
      (inverseInstructions n R hRn T s b h J).length = (instructions n R hRn T s b h J).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn T s b h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn T s b h J).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := FiniteKnownControlWhole.physical_inverse_resources (oldInstructions n R hRn T s h J) b
  simpa only [inverseInstructions, instructions, oldInstructions, TaylorKnownExtraction.pauli_length] using hh

theorem rotationCount_le_old_paid_cost (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J) ≤
      adjointGateCount (TaylorQueryInstructions.compile
        (PauliFiniteInputEvolution.instructions n R hRn T s h J)) := by
  have hh := FiniteKnownControlWhole.rotationCount_le_length (oldInstructions n R hRn T s h J)
  simpa only [oldInstructions, TaylorKnownExtraction.pauli_length] using hh

/-- Compiler-only guarantee on every outer+old vector. The originalCut
interpretation below additionally requires the actual old-frame input. -/
theorem arbitrary_old_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (ξ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n R hRn T s h J + 1))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J) *ᵥ
          (FiniteKnownControlWord.cleanFrame _ *ᵥ ξ) -
        FiniteKnownControlWord.cleanFrame _ *ᵥ
          (FiniteKnownControlReference.controlLift _
            (FiniteKnownControlWord.matrix (oldInstructions n R hRn T s h J)) *ᵥ ξ))‖ ≤
      (4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J) : ℝ) /
        (2 : ℝ) ^ b) * ‖toEuclidean_fromVec ξ‖ :=
  FiniteKnownControlWhole.controlWord_output_error _ b (TaylorKnownExtraction.pauli_legal n R hRn T s h J) ξ

theorem arbitrary_old_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (ξ : Qatlib.Foundations.PureStateMath.QState (Reg (oldWidth n R hRn T s h J + 1))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s b h J) *ᵥ
          (FiniteKnownControlWord.cleanFrame _ *ᵥ ξ) -
        FiniteKnownControlWord.cleanFrame _ *ᵥ
          (FiniteKnownControlReference.controlLift _
            ((FiniteKnownControlWord.matrix (oldInstructions n R hRn T s h J))ᴴ) *ᵥ ξ))‖ ≤
      (4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J) : ℝ) /
        (2 : ℝ) ^ b) * ‖toEuclidean_fromVec ξ‖ :=
  FiniteKnownControlWhole.controlWord_inverse_output_error _ b
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J) ξ

set_option maxHeartbeats 800000 in
/-- Actual paid controlled originalCut evolution on the same physical F.
Every final output wire is compared, including the new AND scratch. -/
theorem original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J) *ᵥ
          inputState n R hRn T s h J ψ0 ψ1 -
        inputState n R hRn T s h J ψ0 (target n R T h J *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  apply controlled_error_of_old_error (oldInstructions n R hRn T s h J) b
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J)
    (oldFrame n R hRn T s h J) (oldFrame_isometry n R hRn T s h J)
    (target n R T h J) (1 / (2 : ℝ) ^ s) (by positivity)
  exact actual_old_error n R hRn T s h J

set_option maxHeartbeats 800000 in
/-- The actual literal inverse controller approximates the inverse original
evolution on the same F, rather than requiring exact old-work reset. -/
theorem original_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s b : ℕ)
    (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s b h J) *ᵥ
          inputState n R hRn T s h J ψ0 ψ1 -
        inputState n R hRn T s h J ψ0 ((target n R T h J)ᴴ *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s +
        4 * (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J) : ℝ) /
          (2 : ℝ) ^ b) * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  apply inverse_controlled_error_of_old_error (oldInstructions n R hRn T s h J) b
    (TaylorKnownExtraction.pauli_legal n R hRn T s h J)
    (oldFrame n R hRn T s h J) (oldFrame_isometry n R hRn T s h J)
    (target n R T h J)ᴴ (1 / (2 : ℝ) ^ s) (by positivity)
  exact inverse_old_error _ _ _
    (reflectionProgramMatrix_unitary _ (TaylorKnownExtraction.pauli_legal n R hRn T s h J))
    (target_unitary n R T h J) _ (actual_old_error n R hRn T s h J)

/-- A finite rational selector for the additional control precision only.
It does not change the actual original packet or its internal error budget. -/
def controlPrecision (rotations s : ℕ) : ℕ :=
  FilteredEvolution.Clock.dyadicBits (8 * (rotations : ℚ) * (2 : ℚ) ^ s)

theorem controlPrecision_budget_rat (rotations s : ℕ) :
    4 * (rotations : ℚ) / (2 : ℚ) ^ (controlPrecision rotations s) ≤
      1 / (2 : ℚ) ^ (s + 1) := by
  have hh := FilteredEvolution.Clock.dyadicBits_bound (8 * (rotations : ℚ) * (2 : ℚ) ^ s)
  change 8 * (rotations : ℚ) * (2 : ℚ) ^ s ≤
    (2 : ℚ) ^ (controlPrecision rotations s) at hh
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ (controlPrecision rotations s))
    (by positivity : (0 : ℚ) < 2 ^ (s + 1))).mpr
  rw [pow_succ]
  nlinarith

theorem controlPrecision_budget (rotations s : ℕ) :
    4 * (rotations : ℝ) / (2 : ℝ) ^ (controlPrecision rotations s) ≤
      1 / (2 : ℝ) ^ (s + 1) := by
  have hh := (Rat.cast_le (K := ℝ)).mpr (controlPrecision_budget_rat rotations s)
  push_cast at hh
  exact hh

/-- Honest sum budget with unchanged internal s. It does not claim 2^-s
after adding a new control approximation. -/
theorem selected_original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    let b := controlPrecision (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J)) s
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn T s b h J) *ᵥ
          inputState n R hRn T s h J ψ0 ψ1 -
        inputState n R hRn T s h J ψ0 (target n R T h J *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s + 1 / (2 : ℝ) ^ (s + 1)) *
        ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  dsimp only
  exact (original_output_error n R hRn T s _ h J ψ0 ψ1).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (controlPrecision_budget _ s))
      (norm_nonneg _))

theorem selected_original_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    let b := controlPrecision (FiniteKnownControlWhole.rotationCount (oldInstructions n R hRn T s h J)) s
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn T s b h J) *ᵥ
          inputState n R hRn T s h J ψ0 ψ1 -
        inputState n R hRn T s h J ψ0 ((target n R T h J)ᴴ *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s + 1 / (2 : ℝ) ^ (s + 1)) *
        ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ := by
  dsimp only
  exact (original_inverse_output_error n R hRn T s _ h J ψ0 ψ1).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (controlPrecision_budget _ s))
      (norm_nonneg _))

/-- Select control precision from the actual rotation count of the explicitly
more accurate base evolution. The requested precision is s, the base is s+1. -/
def accurateControlPrecision (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) : ℕ :=
  controlPrecision (FiniteKnownControlWhole.rotationCount
    (oldInstructions n R hRn T (s + 1) h J)) (s + 1)

def accurateInstructions (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) : List (Instruction (oldWidth n R hRn T (s + 1) h J + 2)) :=
  instructions n R hRn T (s + 1) (accurateControlPrecision n R hRn T s h J) h J

private theorem successor_budget (s : ℕ) :
    1 / (2 : ℝ) ^ (s + 1) + 1 / (2 : ℝ) ^ (s + 1 + 1) ≤ 1 / (2 : ℝ) ^ s := by
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  simp only [pow_succ]
  field_simp
  nlinarith

/-- A finite-input controlled original-cut consumer at the requested 2^-s
precision. The actual initialization uses the explicitly chosen base s+1. -/
theorem accurate_original_output_error (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (accurateInstructions n R hRn T s h J) *ᵥ
          inputState n R hRn T (s + 1) h J ψ0 ψ1 -
        inputState n R hRn T (s + 1) h J ψ0 (target n R T h J *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ :=
  (selected_original_output_error n R hRn T (s + 1) h J ψ0 ψ1).trans
    (mul_le_mul_of_nonneg_right (successor_budget s) (norm_nonneg _))

/-- The literal inverse of the same automatically budgeted emitted word. -/
theorem accurate_original_inverse_output_error (n R : ℕ) (hRn : R ≤ n)
    (T : ℚ) (s : ℕ) (h J : ℕ → ℚ) (ψ0 ψ1 : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (wordAdjoint (accurateInstructions n R hRn T s h J)) *ᵥ
          inputState n R hRn T (s + 1) h J ψ0 ψ1 -
        inputState n R hRn T (s + 1) h J ψ0 ((target n R T h J)ᴴ *ᵥ ψ1))‖ ≤
      (1 / (2 : ℝ) ^ s) * ‖toEuclidean_fromVec (pairState ψ0 ψ1)‖ :=
  (selected_original_inverse_output_error n R hRn T (s + 1) h J ψ0 ψ1).trans
    (mul_le_mul_of_nonneg_right (successor_budget s) (norm_nonneg _))

theorem accurate_resources (n R : ℕ) (hRn : R ≤ n) (T : ℚ) (s : ℕ)
    (h J : ℕ → ℚ) :
    reflectionLegal ((accurateInstructions n R hRn T s h J).map interpret) ∧
      QueryCount (reflectionCompile ((accurateInstructions n R hRn T s h J).map interpret)) = 0 ∧
      GateCount (reflectionCompile ((accurateInstructions n R hRn T s h J).map interpret)) ≤
        31 * adjointGateCount (TaylorQueryInstructions.compile
          (PauliFiniteInputEvolution.instructions n R hRn T (s + 1) h J)) :=
  resources n R hRn T (s + 1) (accurateControlPrecision n R hRn T s h J) h J

end QuantumAlgorithmResearch.DenseHistory.PauliFiniteControlledEvolution
