import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAxisWords

/-! Actual two-wire single-control emission in the existing Gaussian/CX
language. Either physical wire may be the target. Both directed CX calls
are already nearest-neighbor; no additional routing or new alphabet is used.
Negative direction adjoints the same emitted positive word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Canonical wire zero is the control and wire one is the target. -/
def nativeAxisWires2 (target : Fin 2) : Equiv.Perm (Fin 2) :=
  if target=0 then Equiv.swap 0 1 else Equiv.refl _

theorem nativeAxisWires2_target (target : Fin 2) :
    nativeAxisWires2 target 1=target := by
  fin_cases target <;> decide

theorem nativeAxisWires2_control (target : Fin 2) :
    nativeAxisWires2 target 0≠target := by
  fin_cases target <;> decide

def nativeAxisOneLogical (word : List (Fin 4)) (s : Fin 2) :
    List (SelectedNativeInstruction (Fin 2)) :=
  nativeAxisRootWord 1 word++[.inr (0,1)]++
    nativeAxisRootWord 1 (nativeAxisWordChoice (decide (s=0)) word)++[.inr (0,1)]

theorem nativeAxisOneLogical_matrix (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneLogical word s)=
      controlledAxisOneSchedule (gaussianWordMatrix word) s := by
  simp only [nativeAxisOneLogical,selectedNativeWordMatrix_append,nativeAxisRootWord_matrix,
    nativeAxisWordChoice_matrix,decide_eq_true_eq]
  simp only [selectedNativeWordMatrix,operation,selectedNativeGate,Matrix.one_mul,
    controlledAxisOneSchedule,controlledAxisOneFactors,id_eq,Matrix.mul_assoc]

def nativeAxisOneProgram (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    List (SelectedNativeInstruction (Fin 2)) :=
  (nativeAxisOneLogical word s).map (selectedNativeMap (nativeAxisWires2 target).toEmbedding)

theorem nativeAxisOneProgram_matrix (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneProgram target word s)=
      embedSelected (nativeAxisWires2 target).toEmbedding
        (controlledAxisOneSchedule (gaussianWordMatrix word) s) := by
  rw [nativeAxisOneProgram,selectedNativeWordMatrix_mapped,nativeAxisOneLogical_matrix]

theorem nativeAxisOneProgram_error (target : Fin 2) (word : List (Fin 4))
    (s : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖selectedNativeWordMatrix (nativeAxisOneProgram target word s)-
      embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s (B^2))‖≤2*e := by
  rw [nativeAxisOneProgram_matrix,embedSelected_norm_error]
  exact controlledAxisOneSchedule_error _ B s e (gaussianWordMatrix_unitary word) hB haxis he

private theorem nativeAxisOneRootWord_mapped (e : Equiv.Perm (Fin 2)) (t : Fin 2)
    (word : List (Fin 4)) :
    (nativeAxisRootWord t word).map (selectedNativeMap e.toEmbedding)=
      nativeAxisRootWord (e t) word := by
  simp only [nativeAxisRootWord,List.map_map,Function.comp_def,selectedNativeMap]
  rfl

/-- Literal emission: two copies of the same root, with the second copy
adjointed only for pattern one, and the two directed physical CX gates. -/
theorem nativeAxisOneProgram_expansion (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    nativeAxisOneProgram target word s=
      nativeAxisRootWord target word++[.inr (nativeAxisWires2 target 0,target)]++
      nativeAxisRootWord target (nativeAxisWordChoice (decide (s=0)) word)++
      [.inr (nativeAxisWires2 target 0,target)] := by
  simp only [nativeAxisOneProgram,nativeAxisOneLogical,List.map_append,
    nativeAxisOneRootWord_mapped,List.map_cons,List.map_nil,selectedNativeMap,
    Equiv.toEmbedding_apply,nativeAxisWires2_target]

theorem nativeAxisOneProgram_nearest (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    ∀ g ∈ nativeAxisOneProgram target word s, selectedNativeLineNearest g := by
  have hcx : selectedNativeLineNearest
      (Sum.inr (nativeAxisWires2 target 0,target) : SelectedNativeInstruction (Fin 2)) := by
    fin_cases target <;> simp [selectedNativeLineNearest,nativeAxisWires2,Nat.dist]
  intro g hg
  rw [nativeAxisOneProgram_expansion] at hg
  simp only [List.mem_append,List.mem_singleton] at hg
  rcases hg with ((h|h)|h)|h
  · exact nativeAxisRootWord_nearest target word g h
  · subst g; exact hcx
  · exact nativeAxisRootWord_nearest target _ g h
  · subst g; exact hcx

theorem nativeAxisOneProgram_valid (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    ∀ g ∈ nativeAxisOneProgram target word s, selectedNativeValid g := by
  intro g hg
  exact selectedNativeLineNearest_valid g (nativeAxisOneProgram_nearest target word s g hg)

theorem nativeAxisOneProgram_unitary (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneProgram target word s) ∈
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  selectedNativeWordMatrix_unitary _ (nativeAxisOneProgram_valid target word s)

theorem nativeAxisOneProgram_length (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    (nativeAxisOneProgram target word s).length=2*word.length+2 := by
  rw [nativeAxisOneProgram_expansion]
  simp only [List.length_append,nativeAxisRootWord_length,nativeAxisWordChoice_length,
    List.length_cons,List.length_nil]
  omega

def nativeAxisOneSignedProgram (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) : List (SelectedNativeInstruction (Fin 2)) :=
  if negative then selectedNativeAdjointWord (nativeAxisOneProgram target word s)
  else nativeAxisOneProgram target word s

theorem nativeAxisOneSignedProgram_negative (target : Fin 2) (word : List (Fin 4)) (s : Fin 2) :
    nativeAxisOneSignedProgram true target word s=
      selectedNativeAdjointWord (nativeAxisOneProgram target word s) := rfl

theorem nativeAxisOneSignedProgram_matrix (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    let M := embedSelected (nativeAxisWires2 target).toEmbedding
      (controlledAxisOneSchedule (gaussianWordMatrix word) s)
    selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s)=
      if negative then Mᴴ else M := by
  dsimp only
  cases negative
  · exact nativeAxisOneProgram_matrix target word s
  · change selectedNativeWordMatrix (selectedNativeAdjointWord _)=_ᴴ
    rw [selectedNativeAdjointWord_matrix,nativeAxisOneProgram_matrix]

theorem nativeAxisOneSignedProgram_error (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ)
    (he : ‖gaussianWordMatrix word-B‖≤e) :
    let T := embedSelected (nativeAxisWires2 target).toEmbedding (controlledAxisOneTarget s (B^2))
    ‖selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s)-
      (if negative then Tᴴ else T)‖≤2*e := by
  dsimp only
  cases negative
  · exact nativeAxisOneProgram_error target word s B e hB haxis he
  · change ‖selectedNativeWordMatrix (selectedNativeAdjointWord _)-_ᴴ‖≤_
    rw [selectedNativeAdjointWord_matrix,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact nativeAxisOneProgram_error target word s B e hB haxis he

theorem nativeAxisOneSignedProgram_nearest (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    ∀ g ∈ nativeAxisOneSignedProgram negative target word s, selectedNativeLineNearest g := by
  cases negative
  · exact nativeAxisOneProgram_nearest target word s
  · exact selectedNativeAdjointWord_nearest _ (nativeAxisOneProgram_nearest target word s)

theorem nativeAxisOneSignedProgram_unitary (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    selectedNativeWordMatrix (nativeAxisOneSignedProgram negative target word s) ∈
      Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  selectedNativeWordMatrix_unitary _ (fun g hg => selectedNativeLineNearest_valid g
    (nativeAxisOneSignedProgram_nearest negative target word s g hg))

theorem nativeAxisOneSignedProgram_length (negative : Bool) (target : Fin 2)
    (word : List (Fin 4)) (s : Fin 2) :
    (nativeAxisOneSignedProgram negative target word s).length=2*word.length+2 := by
  cases negative
  · exact nativeAxisOneProgram_length target word s
  · exact (selectedNativeAdjointWord_length _).trans (nativeAxisOneProgram_length target word s)

#print axioms nativeAxisWires2
#print axioms nativeAxisWires2_target
#print axioms nativeAxisWires2_control
#print axioms nativeAxisOneLogical
#print axioms nativeAxisOneLogical_matrix
#print axioms nativeAxisOneProgram
#print axioms nativeAxisOneProgram_matrix
#print axioms nativeAxisOneProgram_error
#print axioms nativeAxisOneProgram_expansion
#print axioms nativeAxisOneProgram_nearest
#print axioms nativeAxisOneProgram_valid
#print axioms nativeAxisOneProgram_unitary
#print axioms nativeAxisOneProgram_length
#print axioms nativeAxisOneSignedProgram
#print axioms nativeAxisOneSignedProgram_negative
#print axioms nativeAxisOneSignedProgram_matrix
#print axioms nativeAxisOneSignedProgram_error
#print axioms nativeAxisOneSignedProgram_nearest
#print axioms nativeAxisOneSignedProgram_unitary
#print axioms nativeAxisOneSignedProgram_length
end TrotterLongRangeResearch
