import QuantumAlgorithmResearch.DenseHistory.TaylorSelectAction
import QuantumAlgorithmResearch.DenseHistory.TaylorFreshCorner
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual SELECT to fresh-bank polynomial corner. Coordinates retain comparison
capacity, PREPARE spare work, every bank slot and data. Compression is taken
only after executing the literal complete SELECT, including equality padding.
The supplied oracle equality is only the original fixed-port paid source.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorSelectCorner

open Matrix
open TaylorStageAction TaylorSelectAction TaylorComputedControl TaylorRoutedStage
open TaylorFlagPhases TaylorFiniteInstructions TaylorFreshCorner
open scoped Classical BigOperators

private theorem tensor_one_smul {W Y : Type*} [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] (z : ℂ) (B : Matrix Y Y ℂ) :
    TensorGate (1 : Matrix W W ℂ) (z • B) =
      z • TensorGate (1 : Matrix W W ℂ) B := by
  ext ⟨w,y⟩ ⟨w',y'⟩
  simp only [tensorGate_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem tensor_one_fold {W Y : Type*} [Fintype W] [DecidableEq W]
    [Fintype Y] [DecidableEq Y] (bs : List (Matrix Y Y ℂ)) (A : Matrix Y Y ℂ) :
    (bs.map (fun B => TensorGate (1 : Matrix W W ℂ) B)).foldl
      (fun acc B => B*acc) (TensorGate (1 : Matrix W W ℂ) A) =
      TensorGate (1 : Matrix W W ℂ) (bs.foldl (fun acc B => B*acc) A) := by
  induction bs generalizing A with
  | nil => rfl
  | cons B bs ih =>
    simp only [List.map_cons, List.foldl_cons, tensorGate_mul, Matrix.one_mul]
    exact ih (B*A)

private theorem conditionalBody_tensor (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q) (j : Fin K) :
    conditionalBody q K a n τ V x j =
      TensorGate (1 : Matrix (Reg (q-2)) (Reg (q-2)) ℂ)
        (if j.val+1 ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K
          then zeta (negativeTime τ) • freshLift j V else 1) := by
  by_cases hp : j.val+1 ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K
  · simp [conditionalBody, activeValue, hp, targetBody, tensor_one_smul]
  · have hp' : ¬ (j.val < booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K) := by
      omega
    simp [conditionalBody, activeValue, hp', tensorGate_one]

/-- The actual stage fold keeps every PREPARE spare bit and acts on the raw
length decoded directly from the original LSB input register. -/
theorem stageFold_tensor (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q) :
    stageFold q K a n τ V x (List.finRange K) =
      TensorGate (1 : Matrix (Reg (q-2)) (Reg (q-2)) ℂ)
        (targetStageFold K (booleanWordLSBValue q x) (zeta (negativeTime τ)) V) := by
  let bs := (List.finRange K).map (fun j =>
    if j.val+1 ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K
      then zeta (negativeTime τ) • freshLift j V else 1)
  have hm : (List.finRange K).map (conditionalBody q K a n τ V x) =
      bs.map (fun B => TensorGate (1 : Matrix (Reg (q-2)) (Reg (q-2)) ℂ) B) := by
    dsimp only [bs]
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    exact conditionalBody_tensor q K a n τ V x j
  unfold stageFold targetStageFold
  rw [hm]
  simpa only [tensorGate_one] using
    (tensor_one_fold (W := Reg (q-2)) bs 1)

private theorem ket_column {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : Matrix Y Y ℂ) (i j : Y) : ApplyGate M (Qatlib.Foundations.PureStateMath.Ket j) i = M i j := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

private theorem cleanInput_ket (q K a n : ℕ) (x : Reg q) (j : Target q K a n) :
    cleanInput q K a n x (Qatlib.Foundations.PureStateMath.Ket j) =
      Qatlib.Foundations.PureStateMath.Ket ((stageReadEquiv q K a n).symm (commonPrefix q x,j)) := by
  rw [cleanInput, tensorState_ket_ket]
  funext y
  simp only [relabelState, Function.comp_apply, Equiv.symm_symm, Qatlib.Foundations.PureStateMath.Ket,
    Equiv.apply_eq_iff_eq_symm_apply]

/-- The comparison-clean block is obtained from the actual emitted SELECT.
No stage, padding, or polynomial action law is supplied as an input. -/
theorem comparison_corner (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V) (x : Reg q) :
    compress (encodingFiber (commonPrefix q x))
      (relabelGate (stageReadEquiv q K a n)
        (evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions q K a n τ))))
      (encodingFiber (commonPrefix q x)) =
      paddingScalar q K x • stageFold q K a n τ V x (List.finRange K) := by
  ext i j
  rw [compress_encodingFiber_eq]
  have h := congrArg
    (fun ψ => ψ ((stageReadEquiv q K a n).symm (commonPrefix q x,i)))
    (select_action q K a n τ V Q hQ x (Qatlib.Foundations.PureStateMath.Ket j))
  rw [cleanInput_ket, ket_column] at h
  have hr : (cleanInput q K a n x
      (paddingScalar q K x • ApplyGate (stageFold q K a n τ V x (List.finRange K)) (Qatlib.Foundations.PureStateMath.Ket j)))
      ((stageReadEquiv q K a n).symm (commonPrefix q x,i)) =
      paddingScalar q K x * stageFold q K a n τ V x (List.finRange K) i j := by
    simp only [cleanInput, relabelState, Function.comp_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, TensorState, Pi.smul_apply, smul_eq_mul, ket_column]
    simp [Qatlib.Foundations.PureStateMath.Ket]
  rw [hr] at h
  simpa only [relabelGate, Matrix.reindex_apply, cleanInput, relabelState,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] using h

private theorem preparation_corner (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) (x : Reg q) (w : Reg (q-2)) :
    compress (encodingFiber w) (stageFold q K a n τ V x (List.finRange K))
      (encodingFiber w) =
      targetStageFold K (booleanWordLSBValue q x) (zeta (negativeTime τ)) V := by
  rw [stageFold_tensor]
  ext i j
  rw [compress_encodingFiber_eq, tensorGate_apply, Matrix.one_apply_eq, one_mul]

/-- Clean comparison, fixed PREPARE spare bits and uniform seed bank are
coordinate frames of the original full physical register. The operator in
this definition is the same literal complete finite SELECT as in the costs. -/
noncomputable def physicalCorner (q K a n : ℕ) (τ : ℚ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (x : Reg q) (w : Reg (q-2)) (seed : Reg a) : Matrix (Reg n) (Reg n) ℂ :=
  compress (encodingFiber (fun _ : Fin K => seed))
    (compress (encodingFiber w)
      (compress (encodingFiber (commonPrefix q x))
        (relabelGate (stageReadEquiv q K a n)
          (evaluate Q (TaylorQueryInstructions.compile
            (TaylorSelectWord.instructions q K a n τ))))
        (encodingFiber (commonPrefix q x)))
      (encodingFiber w))
    (encodingFiber (fun _ : Fin K => seed))

/-- Exact corner for every raw length, including invalid overflow labels.
Padding remains the actual equality test at K+2. -/
theorem physicalCorner_exact (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (w : Reg (q-2)) (seed : Reg a) :
    physicalCorner q K a n τ Q x w seed =
      paddingScalar q K x •
        (zeta (negativeTime τ) ^ (selectedSlots K (booleanWordLSBValue q x)).length •
          (compress (encodingFiber seed) V (encodingFiber seed)) ^
            (selectedSlots K (booleanWordLSBValue q x)).length) := by
  rw [physicalCorner, comparison_corner q K a n τ V Q hQ x,
    compress_smul, preparation_corner, compress_smul, targetStageFold_corner]

/-- On supported Taylor labels, the physical corner is exactly the expected
phase times the l-th power of the original single-slot encoded matrix. -/
theorem physicalCorner_of_le (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (hx : booleanWordLSBValue q x ≤ K)
    (w : Reg (q-2)) (seed : Reg a) :
    physicalCorner q K a n τ Q x w seed =
      zeta (negativeTime τ) ^ booleanWordLSBValue q x •
        (compress (encodingFiber seed) V (encodingFiber seed)) ^ booleanWordLSBValue q x := by
  rw [physicalCorner_exact q K a n τ V Q hQ x w seed,
    selectedSlots_length_of_le K (booleanWordLSBValue q x) hx]
  have hn : booleanWordLSBValue q x ≠ K+2 := by omega
  simp only [paddingScalar, hn, decide_false, Bool.false_eq_true, if_false, one_smul]

/-- Overflow executes no active query body; its actual padding phase is retained. -/
theorem physicalCorner_overflow (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (hx : K < booleanWordLSBValue q x)
    (w : Reg (q-2)) (seed : Reg a) :
    physicalCorner q K a n τ Q x w seed =
      paddingScalar q K x • (1 : Matrix (Reg n) (Reg n) ℂ) := by
  rw [physicalCorner_exact q K a n τ V Q hQ x w seed,
    selectedSlots_overflow K (booleanWordLSBValue q x) hx]
  simp

/-- The negative balancing label is handled by the emitted equality/phase word. -/
theorem physicalCorner_negative_padding (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x : Reg q) (hx : booleanWordLSBValue q x = K+2)
    (w : Reg (q-2)) (seed : Reg a) :
    physicalCorner q K a n τ Q x w seed = -(1 : Matrix (Reg n) (Reg n) ℂ) := by
  rw [physicalCorner_overflow q K a n τ V Q hQ x (by omega) w seed]
  simp [paddingScalar, hx]

end QuantumAlgorithmResearch.DenseHistory.TaylorSelectCorner
