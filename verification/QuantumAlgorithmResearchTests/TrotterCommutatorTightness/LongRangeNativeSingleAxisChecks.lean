import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeSingleAxisWords

/-! Complete-type independent consumers for both two-wire targets, both
control patterns and both signs. The finite [0,1] exports test actual emitted
instructions, not a numerical root producer or its approximation guarantee. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem nativeSingleCheck_matrix (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneProgram target word s)=
      embedSelected (nativeAxisWires2 target).toEmbedding
        (controlledAxisOneSchedule (gaussianWordMatrix word) s) :=
  nativeAxisOneProgram_matrix target word s

theorem nativeSingleCheck_error (target : Fin 2) (word : List (Fin 4)) (s : Fin 2)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖selectedNativeWordMatrix (nativeAxisOneProgram target word s)-
      embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s (B^2))‖≤2*e :=
  nativeAxisOneProgram_error target word s B e hB haxis he

theorem nativeSingleCheck_nearest (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    ∀ g ∈ nativeAxisOneProgram target word s, selectedNativeLineNearest g :=
  nativeAxisOneProgram_nearest target word s

theorem nativeSingleCheck_unitary (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneProgram target word s) ∈
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  nativeAxisOneProgram_unitary target word s

theorem nativeSingleCheck_length (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    (nativeAxisOneProgram target word s).length=2*word.length+2 :=
  nativeAxisOneProgram_length target word s

theorem nativeSingleCheck_signedMatrix (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    let M := embedSelected (nativeAxisWires2 target).toEmbedding
      (controlledAxisOneSchedule (gaussianWordMatrix word) s)
    selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s)=
      if negative then Mᴴ else M :=
  nativeAxisOneSignedProgram_matrix negative target word s

theorem nativeSingleCheck_signedError (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    let T := embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s (B^2))
    ‖selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s)-
      (if negative then Tᴴ else T)‖≤2*e :=
  nativeAxisOneSignedProgram_error negative target word s B e hB haxis he

theorem nativeSingleCheck_signedNearest (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    ∀ g ∈ nativeAxisOneSignedProgram negative target word s, selectedNativeLineNearest g :=
  nativeAxisOneSignedProgram_nearest negative target word s

theorem nativeSingleCheck_signedUnitary (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s) ∈
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  nativeAxisOneSignedProgram_unitary negative target word s

theorem nativeSingleCheck_signedLength (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    (nativeAxisOneSignedProgram negative target word s).length=2*word.length+2 :=
  nativeAxisOneSignedProgram_length negative target word s

theorem nativeSingleCheck_sameWordInverse (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    nativeAxisOneSignedProgram true target word s=
      selectedNativeAdjointWord (nativeAxisOneProgram target word s) :=
  nativeAxisOneSignedProgram_negative target word s

theorem nativeSingleCheck_emptyRoot (negative : Bool) (target : Fin 2) (s : Fin 2) :
    (nativeAxisOneSignedProgram negative target [] s).length=2 := by
  simpa using! nativeAxisOneSignedProgram_length negative target [] s

theorem nativeSingleCheck_traceLength (negative : Bool) (target : Fin 2) (s : Fin 2) :
    (nativeAxisOneSignedProgram negative target [0,1] s).length=6 := by
  simpa using! nativeAxisOneSignedProgram_length negative target [0,1] s

theorem nativeSingleCheck_targetControlOrder :
    List.ofFn (nativeAxisWires2 0)=[1,0] ∧ List.ofFn (nativeAxisWires2 1)=[0,1] := by decide

#print axioms nativeSingleCheck_matrix
#print axioms nativeSingleCheck_error
#print axioms nativeSingleCheck_nearest
#print axioms nativeSingleCheck_unitary
#print axioms nativeSingleCheck_length
#print axioms nativeSingleCheck_signedMatrix
#print axioms nativeSingleCheck_signedError
#print axioms nativeSingleCheck_signedNearest
#print axioms nativeSingleCheck_signedUnitary
#print axioms nativeSingleCheck_signedLength
#print axioms nativeSingleCheck_sameWordInverse
#print axioms nativeSingleCheck_emptyRoot
#print axioms nativeSingleCheck_traceLength
#print axioms nativeSingleCheck_targetControlOrder

private def nativeSingleCheckCode : SelectedNativeInstruction (Fin 2) → ℕ × List ℕ
  | .inl (g,v) => (g.val,[v.val])
  | .inr (c,t) => (4,[c.val,t.val])

/- Case id = 4*target + 2*selectedControlBit + negative. The unique other
physical wire is the control. Root [0,1] is chronological; labels 0..3 are
Gaussian gates and label 4 carries the ordered CX control/target pair. -/
#eval "NATIVE_SINGLE_AXIS_WORDS_BEGIN"
#reduce ((List.finRange 2).flatMap (fun target =>
  (List.finRange 2).flatMap (fun selected =>
    [false,true].map (fun negative =>
      (4*target.val+2*selected.val+(if negative then 1 else 0),
        (nativeAxisOneSignedProgram negative target [0,1] selected).map nativeSingleCheckCode)))) :
    List (ℕ × List (ℕ × List ℕ)))
#eval "NATIVE_SINGLE_AXIS_WORDS_END"
end TrotterLongRangeResearch
