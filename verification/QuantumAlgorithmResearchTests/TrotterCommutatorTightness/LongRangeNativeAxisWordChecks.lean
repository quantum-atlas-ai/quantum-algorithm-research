import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAxisWords

/-! Independent complete-type consumers and finite literal traces of the
actual three-wire axis emitter. The fixed trace root [0,1] tests dispatch and
lowering; it is not claimed to be a certified approximation to an axis root. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem nativeAxisCheck_matrix (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoProgram target word s)=
      embedSelected (nativeAxisWires3 target).toEmbedding
        (controlledAxisTwoSchedule (gaussianWordMatrix word) s) :=
  nativeAxisTwoProgram_matrix target word s

theorem nativeAxisCheck_error (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖selectedNativeWordMatrix (nativeAxisTwoProgram target word s)-
      embedSelected (nativeAxisWires3 target).toEmbedding (controlledAxisTwoTarget s (B^4))‖≤4*e :=
  nativeAxisTwoProgram_error target word s B e hB haxis he

theorem nativeAxisCheck_nearest (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    ∀ g ∈ nativeAxisTwoProgram target word s, selectedNativeLineNearest g :=
  nativeAxisTwoProgram_nearest target word s

theorem nativeAxisCheck_unitary (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoProgram target word s) ∈
      Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ :=
  nativeAxisTwoProgram_unitary target word s

theorem nativeAxisCheck_length (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    (nativeAxisTwoProgram target word s).length=
      4*word.length+(if target=1 then 4 else 16) :=
  nativeAxisTwoProgram_length target word s

/-- The negative branch adjoints the same already lowered positive program. -/
theorem nativeAxisCheck_negative_literal (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    nativeAxisTwoSignedProgram true target word s=
      selectedNativeAdjointWord (nativeAxisTwoProgram target word s) := rfl

theorem nativeAxisCheck_signedMatrix (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    let M := embedSelected (nativeAxisWires3 target).toEmbedding
      (controlledAxisTwoSchedule (gaussianWordMatrix word) s)
    selectedNativeWordMatrix (nativeAxisTwoSignedProgram negative target word s)=
      if negative then Mᴴ else M := by
  try dsimp only
  cases negative
  · exact nativeAxisTwoProgram_matrix target word s
  · change selectedNativeWordMatrix (selectedNativeAdjointWord _)=_ᴴ
    rw [selectedNativeAdjointWord_matrix,nativeAxisTwoProgram_matrix]

theorem nativeAxisCheck_signedError (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    let T := embedSelected (nativeAxisWires3 target).toEmbedding
      (controlledAxisTwoTarget s (B^4))
    ‖selectedNativeWordMatrix (nativeAxisTwoSignedProgram negative target word s)-
      (if negative then Tᴴ else T)‖≤4*e :=
  nativeAxisTwoSignedProgram_error negative target word s B e hB haxis he

theorem nativeAxisCheck_signedNearest (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    ∀ g ∈ nativeAxisTwoSignedProgram negative target word s, selectedNativeLineNearest g :=
  nativeAxisTwoSignedProgram_nearest negative target word s

theorem nativeAxisCheck_signedUnitary (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoSignedProgram negative target word s) ∈
      Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ :=
  selectedNativeWordMatrix_unitary _ (fun g hg => selectedNativeLineNearest_valid g
    (nativeAxisTwoSignedProgram_nearest negative target word s g hg))

theorem nativeAxisCheck_signedLength (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    (nativeAxisTwoSignedProgram negative target word s).length=
      4*word.length+(if target=1 then 4 else 16) :=
  nativeAxisTwoSignedProgram_length negative target word s

theorem nativeAxisCheck_rootInverse {V : Type} (target : V) (word : List (Fin 4)) :
    nativeAxisRootWord target (gaussianInverseWord word)=
      selectedNativeAdjointWord (nativeAxisRootWord target word) :=
  nativeAxisRootWord_inverse target word

/-- An empty root does not delete the actual CX schedule. -/
theorem nativeAxisCheck_emptyRootLength (negative : Bool) (target : Fin 3)
    (s : Fin 2 × Fin 2) :
    (nativeAxisTwoSignedProgram negative target [] s).length=
      if target=1 then 4 else 16 := by
  simpa using! nativeAxisTwoSignedProgram_length negative target [] s

theorem nativeAxisCheck_emptyRootNonempty (negative : Bool) (target : Fin 3)
    (s : Fin 2 × Fin 2) :
    nativeAxisTwoSignedProgram negative target [] s≠[] := by
  intro he
  have hh := nativeAxisCheck_emptyRootLength negative target s
  rw [he] at hh
  by_cases ht : target=1 <;> simp [ht] at hh

theorem nativeAxisCheck_traceLength (negative : Bool) (target : Fin 3)
    (s : Fin 2 × Fin 2) :
    (nativeAxisTwoSignedProgram negative target [0,1] s).length=
      if target=1 then 12 else 24 := by
  rw [nativeAxisTwoSignedProgram_length]
  by_cases ht : target=1 <;> simp [ht]

/-- Control coordinates retain their ascending order for every target. -/
theorem nativeAxisCheck_allWireSelections :
    List.ofFn (nativeAxisWires3 0)=[1,2,0] ∧
    List.ofFn (nativeAxisWires3 1)=[0,2,1] ∧
    List.ofFn (nativeAxisWires3 2)=[0,1,2] := by decide

#print axioms nativeAxisCheck_matrix
#print axioms nativeAxisCheck_error
#print axioms nativeAxisCheck_nearest
#print axioms nativeAxisCheck_unitary
#print axioms nativeAxisCheck_length
#print axioms nativeAxisCheck_negative_literal
#print axioms nativeAxisCheck_signedMatrix
#print axioms nativeAxisCheck_signedError
#print axioms nativeAxisCheck_signedNearest
#print axioms nativeAxisCheck_signedUnitary
#print axioms nativeAxisCheck_signedLength
#print axioms nativeAxisCheck_rootInverse
#print axioms nativeAxisCheck_emptyRootLength
#print axioms nativeAxisCheck_emptyRootNonempty
#print axioms nativeAxisCheck_traceLength
#print axioms nativeAxisCheck_allWireSelections

private def nativeAxisCheckCode : SelectedNativeInstruction (Fin 3) → ℕ × List ℕ
  | .inl (g,v) => (g.val,[v.val])
  | .inr (c,t) => (4,[c.val,t.val])

/- Exactly 24 cases. Case id = 8*target + 4*s₀ + 2*s₁ + negative,
where s₀/s₁ belong to the ascending non-target physical control wires.
The root [0,1] is chronological. Labels 0..3 are Gaussian; 4 is CX. -/
#eval "NATIVE_AXIS_WORDS_BEGIN"
#reduce ((List.finRange 3).flatMap (fun target =>
  (List.finRange 2).flatMap (fun s₀ =>
    (List.finRange 2).flatMap (fun s₁ =>
      [false,true].map (fun negative =>
        (8*target.val+4*s₀.val+2*s₁.val+(if negative then 1 else 0),
          (nativeAxisTwoSignedProgram negative target [0,1] (s₀,s₁)).map nativeAxisCheckCode))))) :
    List (ℕ × List (ℕ × List ℕ)))
#eval "NATIVE_AXIS_WORDS_END"
end TrotterLongRangeResearch
