import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFrameWordError
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeSingleAxisWords
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeGrayRoots

/-! The ideal selected single-control Y half-turn is the exact signed
current-to-after Gray frame in the addressed big-endian basis. This is a
matrix identity; finite root production and its error remain separate. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem two_wire_decode (i : Fin 4) :
    (nativeBigEndianEquiv 2).symm i =
      if i=0 then ![0,0] else if i=1 then ![0,1]
      else if i=2 then ![1,0] else ![1,1] := by
  fin_cases i <;> decide

theorem nativeGrayStep2_positive (s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2) (controlledAxisOneTarget s signedFrameJ)=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (pairConfigEquiv (s,0)))
        (nativeBigEndianEquiv 2 (pairConfigEquiv (s,1)))) := by
  ext i j
  rw [matrixFrameMatrix_entry]
  simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,two_wire_decode]
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [relabelGate,controlledAxisOneTarget,matrixFrameMatrix_entry,signedFrameStep,
      signedFrameJ,nativeBigEndianEquiv_pair,finProdFinEquiv,Fin.ext_iff,
      Matrix.conjTranspose_apply]

theorem nativeGrayStep2_negative (s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2) (controlledAxisOneTarget s signedFrameJᴴ)=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (pairConfigEquiv (s,1)))
        (nativeBigEndianEquiv 2 (pairConfigEquiv (s,0)))) := by
  ext i j
  rw [matrixFrameMatrix_entry]
  simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,two_wire_decode]
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [relabelGate,controlledAxisOneTarget,matrixFrameMatrix_entry,signedFrameStep,
      signedFrameJ,nativeBigEndianEquiv_pair,finProdFinEquiv,Fin.ext_iff,
      Matrix.conjTranspose_apply]

/-- A complete two-wire control pattern whose target bit is b. -/
def nativeGrayConfig2 (target s b : Fin 2) : Fin 2 → Fin 2 :=
  fun w => if w=target then b else s

/-- A physical-wire permutation does not constrain any register input. -/
private theorem nativeAxisPermutationEmbed (target : Fin 2)
    (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    embedSelected (nativeAxisWires2 target).toEmbedding A x y =
      A (x ∘ nativeAxisWires2 target) (y ∘ nativeAxisWires2 target) := by
  rw [embedSelected_apply]
  have hr : ∀ p : Fin 2, p ∈ Set.range (nativeAxisWires2 target).toEmbedding := by
    intro p
    exact ⟨(nativeAxisWires2 target).symm p, (nativeAxisWires2 target).apply_symm_apply p⟩
  simp only [hr,not_true_eq_false,IsEmpty.forall_iff,implies_true,if_true]
  rfl

/-- Both possible physical target wires, all control patterns and the exact
signed current-to-after orientation. -/
theorem nativeGrayStep2_selected_positive (target s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
        (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))) := by
  ext i j
  rw [matrixFrameMatrix_entry]
  simp only [relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,two_wire_decode,
    nativeAxisPermutationEmbed]
  fin_cases target <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [controlledAxisOneTarget,signedFrameStep,signedFrameJ,nativeGrayConfig2,
      nativeAxisWires2,Fin.ext_iff,nativeBigEndianEquiv_apply_val,Fin.sum_univ_two]

theorem nativeGrayStep2_selected_negative (target s : Fin 2) :
    relabelGate (nativeBigEndianEquiv 2)
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))ᴴ=
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
        (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))) := by
  ext i j
  rw [matrixFrameMatrix_entry]
  simp only [Matrix.conjTranspose_apply,relabelGate,Matrix.reindex_apply,
    Matrix.submatrix_apply,two_wire_decode,nativeAxisPermutationEmbed]
  fin_cases target <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [controlledAxisOneTarget,signedFrameStep,signedFrameJ,nativeGrayConfig2,
      nativeAxisWires2,Fin.ext_iff,nativeBigEndianEquiv_apply_val,Fin.sum_univ_two,
      Matrix.conjTranspose_apply]

/-- Either physical target and either signed current bit use the SAME actual
single-control word and its whole inverse, with the original full-space error. -/
theorem nativeGrayStep2_selected_actual (negative : Bool) (target s : Fin 2)
    (word : List (Fin 4)) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (hhalf : B^2=signedFrameJ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram negative target word s)-
      (if negative then
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0)))
      else
        matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 0))
          (nativeBigEndianEquiv 2 (nativeGrayConfig2 target s 1))))‖≤2*e := by
  have hh := nativeAxisOneSignedProgram_error negative target word s B e hB haxis he
  try dsimp only at hh
  rw [hhalf] at hh
  cases negative
  · have hrel := l2_norm_relabelGate_sub (nativeBigEndianEquiv 2)
      (selectedNativeWordMatrix (nativeAxisOneSignedProgram false target word s))
      (embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))
    rw [nativeGrayStep2_selected_positive target s] at hrel
    change ‖nativeIntegerWord (nativeAxisOneSignedProgram false target word s)-_‖=_ at hrel
    simpa using! hrel.le.trans hh
  · have hrel := l2_norm_relabelGate_sub (nativeBigEndianEquiv 2)
      (selectedNativeWordMatrix (nativeAxisOneSignedProgram true target word s))
      ((embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s signedFrameJ))ᴴ)
    rw [nativeGrayStep2_selected_negative target s] at hrel
    change ‖nativeIntegerWord (nativeAxisOneSignedProgram true target word s)-_‖=_ at hrel
    simpa using! hrel.le.trans hh

/-- Selecting the other physical wire preserves exactly the original input
configuration; no separate basis or control-pattern oracle is assumed. -/
theorem nativeGrayConfig2_input (x : Fin 2 → Fin 2) (target : Fin 2) :
    nativeGrayConfig2 target (x (nativeAxisWires2 target 0)) (x target)=x := by
  funext w
  fin_cases target <;> fin_cases w <;> simp [nativeGrayConfig2,nativeAxisWires2]

theorem nativeGrayConfig2_flipped (x : Fin 2 → Fin 2) (target : Fin 2) :
    nativeGrayConfig2 target (x (nativeAxisWires2 target 0)) (nativeFlipBit (x target))=
      Function.update x target (nativeFlipBit (x target)) := by
  funext w
  fin_cases target <;> fin_cases w <;>
    simp [nativeGrayConfig2,nativeAxisWires2,Function.update]

/-- Original input bit selects the sign, original other wire supplies the
control, and the half-root error is charged to the same actual native word. -/
theorem nativeGrayStep2_input_actual (x : Fin 2 → Fin 2) (target : Fin 2)
    (word : List (Fin 4)) (e : ℝ)
    (he : ‖gaussianWordMatrix word-nativeGrayHalfRoot‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram (decide (x target=1)) target word
        (x (nativeAxisWires2 target 0)))-
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 x)
        (nativeBigEndianEquiv 2 (Function.update x target (nativeFlipBit (x target)))))‖≤2*e := by
  let s := x (nativeAxisWires2 target 0)
  have hc := nativeGrayConfig2_input x target
  have hf := nativeGrayConfig2_flipped x target
  by_cases h0 : x target=0
  · have hf1 : nativeFlipBit (x target)=1 := by simp [nativeFlipBit,h0]
    have hbefore : nativeGrayConfig2 target s 0=x := by simpa [s,h0] using! hc
    have hafter : nativeGrayConfig2 target s 1=
        Function.update x target (nativeFlipBit (x target)) := by simpa [s,hf1] using! hf
    have hh := nativeGrayStep2_selected_actual false target s word nativeGrayHalfRoot e
      nativeGrayHalfRoot_unitary nativeGrayHalfRoot_axis nativeGrayHalfRoot_square he
    simpa [s,h0,hbefore,hafter] using! hh
  · have h1 : x target=1 := by
      apply Fin.ext
      have hv := (x target).isLt
      have hn : (x target).val ≠ 0 := fun h => h0 (Fin.ext h)
      omega
    have hf0 : nativeFlipBit (x target)=0 := by simp [nativeFlipBit,h1]
    have hbefore : nativeGrayConfig2 target s 1=x := by simpa [s,h1] using! hc
    have hafter : nativeGrayConfig2 target s 0=
        Function.update x target (nativeFlipBit (x target)) := by simpa [s,hf0] using! hf
    have hh := nativeGrayStep2_selected_actual true target s word nativeGrayHalfRoot e
      nativeGrayHalfRoot_unitary nativeGrayHalfRoot_axis nativeGrayHalfRoot_square he
    simpa [s,h1,hbefore,hafter] using! hh

#print axioms nativeGrayConfig2_input
#print axioms nativeGrayConfig2_flipped
#print axioms nativeGrayStep2_input_actual

#print axioms nativeGrayConfig2
#print axioms nativeGrayStep2_selected_positive
#print axioms nativeGrayStep2_selected_negative
#print axioms nativeGrayStep2_selected_actual

private theorem nativeAxisIdentityEmbed (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    embedSelected (nativeAxisWires2 1).toEmbedding A=A := by
  ext x y
  rw [embedSelected_apply]
  simp [nativeAxisWires2,Function.comp_def]

/-- The actual same Gaussian root word, with ideal square exactly the signed
half-turn, pays the real two-control-macro root error in full matrix norm. -/
theorem nativeGrayStep2_positive_actual (s : Fin 2) (word : List (Fin 4))
    (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (hhalf : B^2=signedFrameJ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram false 1 word s)-
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (pairConfigEquiv (s,0)))
        (nativeBigEndianEquiv 2 (pairConfigEquiv (s,1))))‖≤2*e := by
  have hh := nativeAxisOneSignedProgram_error false 1 word s B e hB haxis he
  try dsimp only at hh
  rw [hhalf,nativeAxisIdentityEmbed] at hh
  have hrel := l2_norm_relabelGate_sub (nativeBigEndianEquiv 2)
    (selectedNativeWordMatrix (nativeAxisOneSignedProgram false 1 word s))
    (controlledAxisOneTarget s signedFrameJ)
  rw [nativeGrayStep2_positive s] at hrel
  change ‖nativeIntegerWord (nativeAxisOneSignedProgram false 1 word s)-_‖=_ at hrel
  rw [hrel]
  exact hh

/-- A negative half-turn is the full inverse of the SAME emitted positive word. -/
theorem nativeGrayStep2_negative_actual (s : Fin 2) (word : List (Fin 4))
    (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (hhalf : B^2=signedFrameJ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖nativeIntegerWord (nativeAxisOneSignedProgram true 1 word s)-
      matrixFrameMatrix (signedFrameStep (nativeBigEndianEquiv 2 (pairConfigEquiv (s,1)))
        (nativeBigEndianEquiv 2 (pairConfigEquiv (s,0))))‖≤2*e := by
  have hh := nativeAxisOneSignedProgram_error true 1 word s B e hB haxis he
  try dsimp only at hh
  rw [hhalf,nativeAxisIdentityEmbed] at hh
  have hrel := l2_norm_relabelGate_sub (nativeBigEndianEquiv 2)
    (selectedNativeWordMatrix (nativeAxisOneSignedProgram true 1 word s))
    ((controlledAxisOneTarget s signedFrameJ)ᴴ)
  have htarget : relabelGate (nativeBigEndianEquiv 2) ((controlledAxisOneTarget s signedFrameJ)ᴴ)=
      relabelGate (nativeBigEndianEquiv 2) (controlledAxisOneTarget s signedFrameJᴴ) := by
    congr 1
    ext x y
    simp only [controlledAxisOneTarget,Matrix.conjTranspose_apply]
    split_ifs <;> simp_all [Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]
  rw [htarget,nativeGrayStep2_negative s] at hrel
  change ‖nativeIntegerWord (nativeAxisOneSignedProgram true 1 word s)-_‖=_ at hrel
  rw [hrel]
  exact hh

#print axioms nativeGrayStep2_positive_actual
#print axioms nativeGrayStep2_negative_actual
#print axioms nativeGrayStep2_positive
#print axioms nativeGrayStep2_negative
end TrotterLongRangeResearch
