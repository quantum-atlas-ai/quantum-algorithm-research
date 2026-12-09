import QuantumAlgorithmResearch.DenseHistory.TaylorSelectCorner
import QuantumAlgorithmResearch.DenseHistory.TaylorPreparationPlacement
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Reference PREPARE / actual SELECT / reference PREPARE-adjoint corner.
The reference PREPARE is the actual placed referenceSteps, not a supplied
state-preparation law. SELECT is the literal emitted finite query word.
Only its original fixed-port source equality is assumed.

Positive total mass is needed
only for the reference preparation identity. Zero individual masses and all
overflow labels are kept in the finite Born-weight sum.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorReferenceLCU

open Matrix
open TaylorStageAction TaylorSelectAction TaylorSelectCorner TaylorRoutedStage
open TaylorFiniteInstructions TaylorPrefixMasses
open scoped Classical BigOperators

private theorem ket_column {Y : Type*} [Fintype Y] [DecidableEq Y]
    (M : Matrix Y Y ℂ) (i j : Y) : ApplyGate M (Qatlib.Foundations.PureStateMath.Ket j) i = M i j := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]

/-- Actual full-register point, retaining every region of the SELECT layout. -/
def sectorPoint (q K a n : ℕ) (x : Reg q) (seed : Reg a) (i : Reg n) :
    Physical q K a n :=
  (stageReadEquiv q K a n).symm
    (commonPrefix q x, (ZeroStr (q-2), (fun _ : Fin K => seed, i)))

noncomputable def sectorFrame (q K a n : ℕ) (x : Reg q) (seed : Reg a) :
    Matrix (Physical q K a n) (Reg n) ℂ :=
  Matrix.of (fun y i => if y = sectorPoint q K a n x seed i then 1 else 0)

private theorem pointFrame_corner {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (f g : I → H) (M : Matrix H H ℂ) (i j : I) :
    compress (Matrix.of (fun y k => if y = f k then (1:ℂ) else 0)) M
      (Matrix.of (fun y k => if y = g k then (1:ℂ) else 0)) i j = M (f i) (g j) := by
  unfold compress
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite, star_one, star_zero]
  have hs : ∀ y : H,
      (∑ z : H, (if z = f i then (1:ℂ) else 0) * M z y) = M (f i) y :=
    fun y => sum_fiber_mul_left (f i) (fun z => M z y)
  simp only [hs]
  simpa only [mul_ite] using sum_fiber_mul_right (g j) (fun y => M (f i) y)

private theorem sectorFrame_corner (q K a n : ℕ) (x y : Reg q) (seed : Reg a)
    (M : Matrix (Physical q K a n) (Physical q K a n) ℂ) (i j : Reg n) :
    compress (sectorFrame q K a n x seed) M (sectorFrame q K a n y seed) i j =
      M (sectorPoint q K a n x seed i) (sectorPoint q K a n y seed j) :=
  pointFrame_corner _ _ M i j

private theorem commonPrefix_injective (q : ℕ) : Function.Injective (commonPrefix q) := by
  intro x y h
  funext i
  have hi := congrFun h (⟨i.val, by
    dsimp only [TaylorSelectStage.compareWidth]; omega⟩ : Fin (TaylorSelectStage.compareWidth q))
  simpa [commonPrefix, booleanDAGInput, i.isLt] using hi

private theorem cleanInput_ket (q K a n : ℕ) (x : Reg q) (seed : Reg a) (i : Reg n) :
    cleanInput q K a n x (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (q-2), (fun _ : Fin K => seed,i))) =
      Qatlib.Foundations.PureStateMath.Ket (sectorPoint q K a n x seed i) := by
  rw [cleanInput, tensorState_ket_ket]
  funext y
  simp only [relabelState, Function.comp_apply, Equiv.symm_symm, Qatlib.Foundations.PureStateMath.Ket, sectorPoint,
    Equiv.apply_eq_iff_eq_symm_apply]

/-- Different raw length sectors have zero cross-corner under actual SELECT.
This follows from actual prefix restoration, not from an assumed block law. -/
theorem sector_cross (q K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle q K a n ⟨0,hK⟩ V)
    (x y : Reg q) (hxy : x ≠ y) (seed : Reg a) :
    compress (sectorFrame q K a n x seed)
      (evaluate Q (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ)))
      (sectorFrame q K a n y seed) = 0 := by
  ext i j
  rw [sectorFrame_corner]
  have h := congrArg (fun ψ => ψ (sectorPoint q K a n x seed i))
    (select_action q K a n τ V Q hQ y
      (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (q-2), (fun _ : Fin K => seed,j))))
  rw [cleanInput_ket, ket_column] at h
  have hp : commonPrefix q x ≠ commonPrefix q y :=
    fun he => hxy (commonPrefix_injective q he)
  simpa [cleanInput, sectorPoint, relabelState, TensorState, Qatlib.Foundations.PureStateMath.Ket, hp] using h

/-- The diagonal sector is exactly the previously proved physical bank corner. -/
theorem sector_diagonal (q K a n : ℕ) (τ : ℚ)
    (Q : Matrix (Physical q K a n) (Physical q K a n) ℂ)
    (x : Reg q) (seed : Reg a) :
    compress (sectorFrame q K a n x seed)
      (evaluate Q (TaylorQueryInstructions.compile (TaylorSelectWord.instructions q K a n τ)))
      (sectorFrame q K a n x seed) =
      physicalCorner q K a n τ Q x (ZeroStr (q-2)) seed := by
  ext i j
  simp only [sectorFrame_corner, physicalCorner, compress_encodingFiber_eq,
    relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, sectorPoint]

private theorem encode_injective (q : ℕ) :
    Function.Injective (fun l : Fin (2^q) => booleanWordEncode q l.val) := by
  intro l k h
  apply Fin.ext
  have hv := congrArg (booleanWordLSBValue q) h
  simpa only [boolean_word_encode_value, Nat.mod_eq_of_lt l.isLt,
    Nat.mod_eq_of_lt k.isLt] using hv

/-- Full coordinates of every actual placed reference leaf. -/
theorem leaf_coordinates (q K a n : ℕ) (s : Physical q K a n) (l : ℕ) :
    stageReadEquiv q K a n (TaylorPreparationPlacement.leaf q K a n s l) =
      (commonPrefix q (booleanWordEncode q l),
        (ZeroStr (q-2), (stageReadEquiv q K a n s).2.2)) := by
  apply Prod.ext
  · funext i
    change TaylorPreparationPlacement.leaf q K a n s l
      (TaylorSelectStage.compareEmbedding q K a n i) =
      booleanDAGInput q (20*q+10) 1 (booleanWordEncode q l) (fun _ => false) i
    by_cases hi : i.val < q
    · let j : Fin q := ⟨i.val,hi⟩
      have hw : TaylorSelectStage.compareEmbedding q K a n i =
          TaylorPreparationPlacement.lengthWire q K a n j := by
        apply Fin.ext
        rw [TaylorSelectStage.compareEmbedding_val,
          TaylorPreparationPlacement.lengthWire,
          TaylorPreparationPlacement.placement_length]
      rw [hw]
      have hb := congrFun (TaylorPreparationPlacement.leaf_length_bits q K a n s l) j
      simpa only [TaylorPreparationPlacement.readLength, booleanDAGInput, dif_pos hi] using hb
    · rw [TaylorPreparationPlacement.leaf_comparison_zero q K a n s l _
        (by change q ≤ i.val; omega) (by exact i.isLt)]
      simp [booleanDAGInput, hi]
  · apply Prod.ext
    · funext i
      change TaylorPreparationPlacement.leaf q K a n s l
        (TaylorSelectStage.prepareWorkWire q K a n i) = false
      have hw : TaylorSelectStage.prepareWorkWire q K a n i =
          TaylorPreparationPlacement.prepareWorkWire q K a n i := by
        apply Fin.ext
        rw [TaylorPreparationPlacement.prepareWorkWire_val]
        rfl
      rw [hw]
      exact TaylorPreparationPlacement.leaf_prepare_work_zero q K a n s l i
    · apply Prod.ext
      · funext slot bit
        change TaylorPreparationPlacement.leaf q K a n s l
            (TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a n slot bit) =
          s (TaylorPhysicalBankSwap.bankWire (TaylorSelectStage.bankOffset q) K a n slot bit)
        exact TaylorPreparationPlacement.leaf_bankData_retained q K a n s l _
          (TaylorPhysicalBankSwap.bankWire_bounds _ K a n slot bit).1
      · funext i
        change TaylorPreparationPlacement.leaf q K a n s l
            (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n i) =
          s (TaylorPhysicalBankSwap.dataWire (TaylorSelectStage.bankOffset q) K a n i)
        exact TaylorPreparationPlacement.leaf_bankData_retained q K a n s l _ (by
          change TaylorSelectStage.bankOffset q ≤ TaylorSelectStage.bankOffset q+K*a+i.val
          omega)

/-- Physical background with the same computational seed in each bank slot. -/
def background (q K a n : ℕ) (seed : Reg a) (i : Reg n) : Physical q K a n :=
  (stageReadEquiv q K a n).symm
    (ZeroStr (TaylorSelectStage.compareWidth q),
      (ZeroStr (q-2), (fun _ : Fin K => seed,i)))

private theorem leaf_background (q K a n : ℕ) (seed : Reg a) (i : Reg n) (l : ℕ) :
    TaylorPreparationPlacement.leaf q K a n (background q K a n seed i) l =
      sectorPoint q K a n (booleanWordEncode q l) seed i := by
  apply (stageReadEquiv q K a n).injective
  rw [leaf_coordinates]
  simp only [background, sectorPoint, Equiv.apply_symm_apply]

/-- The actual all-zero preparation regions, product basis seed bank, and data frame. -/
noncomputable def initialFrame (weights : List ℕ) (K a n : ℕ) (seed : Reg a) :
    Matrix (Physical (width weights) K a n) (Reg n) ℂ :=
  Matrix.of (fun y i => Qatlib.Foundations.PureStateMath.Ket (TaylorPreparationPlacement.cleanBackground (width weights) K a n
    (background (width weights) K a n seed i)) y)

noncomputable def amplitude (weights : List ℕ) (l : Fin (2^width weights)) : ℂ :=
  (Real.sqrt ((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ)) : ℂ)

noncomputable def referenceMatrix (weights : List ℕ) (K a n : ℕ) :
    Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ :=
  reflectionProgramMatrix (TaylorPreparationPlacement.referenceSteps weights K a n)

/-- The prepared frame is derived from the actual referenceSteps in this layout. -/
theorem reference_prepared_frame (weights : List ℕ) (K a n : ℕ) (seed : Reg a)
    (hM : 0 < weights.sum) :
    referenceMatrix weights K a n * initialFrame weights K a n seed =
      ∑ l : Fin (2^width weights), amplitude weights l •
        sectorFrame (width weights) K a n (booleanWordEncode (width weights) l.val) seed := by
  ext y i
  have h := congrFun
    (TaylorPreparationPlacement.reference_run_background weights K a n
      (background (width weights) K a n seed i) hM) y
  rw [TaylorPreparationPlacement.placed_target_sum] at h
  simpa only [referenceMatrix, initialFrame, Matrix.mul_apply, Matrix.of_apply,
    ApplyGate, Matrix.mulVec, dotProduct, run_reflectionCompile, Finset.sum_apply,
    Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, leaf_background,
    sectorFrame, amplitude, Qatlib.Foundations.PureStateMath.Ket,
    TaylorPreparationPlacement.wireCount, TaylorPreparationPlacement.bankOffset,
    TaylorPreparationPlacement.compareWidth, TaylorSelectStage.wireCount,
    TaylorSelectStage.bankOffset, TaylorSelectStage.compareWidth,
    TaylorPhysicalBankSwap.wireCount] using h

private theorem compress_sum_diagonal {H I J : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : J → Matrix H I ℂ) (M : Matrix H H ℂ) (a : J → ℂ)
    (hoff : ∀ j k, j ≠ k → compress (F j) M (F k) = 0) :
    compress (∑ j, a j • F j) M (∑ j, a j • F j) =
      ∑ j, (star (a j)*a j) • compress (F j) M (F j) := by
  have hexpand : compress (∑ j, a j • F j) M (∑ j, a j • F j) =
      ∑ j, ∑ k, (star (a j)*a k) • compress (F j) M (F k) := by
    simp only [compress, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (a k) (star (a j))]
  rw [hexpand]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_eq_single j
  · intro k _ hkj
    rw [hoff j k (Ne.symm hkj), smul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ j))

/-- General positive-mass reference sandwich, with the actual SELECT sectors.
The sum includes zero masses and all raw overflow labels. -/
theorem reference_born_corner (weights : List ℕ) (K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (hM : 0 < weights.sum) (seed : Reg a) :
    compress (initialFrame weights K a n seed)
      ((referenceMatrix weights K a n)ᴴ *
        evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)) *
        referenceMatrix weights K a n)
      (initialFrame weights K a n seed) =
      ∑ l : Fin (2^width weights),
        (star (amplitude weights l)*amplitude weights l) •
          physicalCorner (width weights) K a n τ Q
            (booleanWordEncode (width weights) l.val) (ZeroStr (width weights-2)) seed := by
  have hc : compress (initialFrame weights K a n seed)
      ((referenceMatrix weights K a n)ᴴ *
        evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)) *
        referenceMatrix weights K a n)
      (initialFrame weights K a n seed) =
      compress (referenceMatrix weights K a n * initialFrame weights K a n seed)
        (evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)))
        (referenceMatrix weights K a n * initialFrame weights K a n seed) := by
    simp only [compress, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hc, reference_prepared_frame weights K a n seed hM]
  rw [compress_sum_diagonal]
  · apply Finset.sum_congr rfl
    intro l _
    rw [sector_diagonal]
  · intro l k hlk
    exact sector_cross (width weights) K a n τ V Q hQ _ _
      (fun he => hlk (encode_injective (width weights) he)) seed

/-- Born weight of the actual reference amplitude, including zero entries. -/
theorem amplitude_born (weights : List ℕ) (l : Fin (2^width weights)) :
    star (amplitude weights l)*amplitude weights l =
      ((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) : ℂ) := by
  have hn : (0:ℝ) ≤ (weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) := by positivity
  simp only [amplitude, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast (show Real.sqrt ((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ)) *
      Real.sqrt ((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ)) =
        (weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) by
    simpa only [pow_two] using Real.sq_sqrt hn)

/-- The exact reference sandwich is the natural-table probability sum of
actual physical SELECT corners, with no branchwise division assumptions. -/
theorem reference_probability_corner (weights : List ℕ) (K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (hM : 0 < weights.sum) (seed : Reg a) :
    compress (initialFrame weights K a n seed)
      ((referenceMatrix weights K a n)ᴴ *
        evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)) *
        referenceMatrix weights K a n)
      (initialFrame weights K a n seed) =
      ∑ l : Fin (2^width weights),
        (((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) : ℂ)) •
          physicalCorner (width weights) K a n τ Q
            (booleanWordEncode (width weights) l.val) (ZeroStr (width weights-2)) seed := by
  rw [reference_born_corner weights K a n τ V Q hQ hM seed]
  simp only [amplitude_born]

/-- The full reference sandwich is a weighted polynomial in the actual
single-slot corner. Raw overflow is total: its exponent is zero and only
the real K+2 equality word changes its sign. -/
theorem reference_polynomial_corner (weights : List ℕ) (K a n : ℕ) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Physical (width weights) K a n) (Physical (width weights) K a n) ℂ)
    (hQ : ∀ hK : 0 < K, Q = portOracle (width weights) K a n ⟨0,hK⟩ V)
    (hM : 0 < weights.sum) (seed : Reg a) :
    compress (initialFrame weights K a n seed)
      ((referenceMatrix weights K a n)ᴴ *
        evaluate Q (TaylorQueryInstructions.compile
          (TaylorSelectWord.instructions (width weights) K a n τ)) *
        referenceMatrix weights K a n)
      (initialFrame weights K a n seed) =
      ∑ l : Fin (2^width weights),
        (((weights.getD l.val 0 : ℝ)/(weights.sum:ℝ) : ℂ)) •
          ((if decide (l.val=K+2) then (-1:ℂ) else 1) •
            (TaylorFlagPhases.zeta (TaylorFlagPhases.negativeTime τ) ^
                (TaylorFreshCorner.selectedSlots K l.val).length •
              (compress (encodingFiber seed) V (encodingFiber seed)) ^
                (TaylorFreshCorner.selectedSlots K l.val).length)) := by
  rw [reference_probability_corner weights K a n τ V Q hQ hM seed]
  apply Finset.sum_congr rfl
  intro l _
  rw [physicalCorner_exact (width weights) K a n τ V Q hQ]
  simp only [paddingScalar, boolean_word_encode_value, Nat.mod_eq_of_lt l.isLt]

end QuantumAlgorithmResearch.DenseHistory.TaylorReferenceLCU
