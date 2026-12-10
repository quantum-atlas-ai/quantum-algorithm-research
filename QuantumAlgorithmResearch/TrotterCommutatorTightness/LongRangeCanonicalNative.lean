import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeVisit

/-! The actual inverse-closed mixed Gaussian/CX alphabet and its canonical
positive-time dispatcher. All matrices interpret chronological instruction
lists; negative time reverses and adjoints the same selected positive word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def selectedNativeAdjointInstruction {V : Type} :
    SelectedNativeInstruction V → SelectedNativeInstruction V
  | .inl p => .inl (gaussianAdjointLabel p.1,p.2)
  | .inr p => .inr p

def selectedNativeAdjointWord {V : Type}
    (word : List (SelectedNativeInstruction V)) : List (SelectedNativeInstruction V) :=
  word.reverse.map selectedNativeAdjointInstruction

theorem selectedNativeAdjointInstruction_involutive {V : Type}
    (g : SelectedNativeInstruction V) :
    selectedNativeAdjointInstruction (selectedNativeAdjointInstruction g)=g := by
  cases g with
  | inl p => simp only [selectedNativeAdjointInstruction,gaussianAdjointLabel_involutive]
  | inr _ => rfl

private theorem canonicalPairCnot_adjoint : pairCnotᴴ=pairCnot := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [Matrix.conjTranspose_apply,pairCnot,relabelGate,CNOT,permMatrix,cnotFlip,
      boolEquivFin2]

private theorem canonicalPhysicalCX_adjoint {V : Type} [Fintype V] [DecidableEq V]
    (u v : V) : (physicalCX u v)ᴴ=physicalCX u v := by
  ext x y
  change star (if (∀ w : V, w ≠ u → w ≠ v → y w=x w) then
      pairCnot (y u,y v) (x u,x v) else 0)=
    (if (∀ w : V, w ≠ u → w ≠ v → x w=y w) then
      pairCnot (x u,x v) (y u,y v) else 0)
  by_cases hr : ∀ w : V, w ≠ u → w ≠ v → x w=y w
  · have hr' : ∀ w : V, w ≠ u → w ≠ v → y w=x w :=
      fun w hu hv => (hr w hu hv).symm
    rw [if_pos hr,if_pos hr']
    exact congrFun (congrFun canonicalPairCnot_adjoint (x u,x v)) (y u,y v)
  · have hr' : ¬∀ w : V, w ≠ u → w ≠ v → y w=x w :=
      fun h => hr (fun w hu hv => (h w hu hv).symm)
    simp only [if_neg hr,if_neg hr',star_zero]

theorem selectedNativeGate_adjoint {V : Type} [Fintype V] [DecidableEq V]
    (g : SelectedNativeInstruction V) :
    selectedNativeGate (selectedNativeAdjointInstruction g)=(selectedNativeGate g)ᴴ := by
  cases g with
  | inl p =>
    exact (congrArg (embedOneQubit p.2) (gaussianGateMatrix_adjoint p.1)).trans
      (embedOneQubit_conjTranspose p.2 (gaussianGateMatrix p.1)).symm
  | inr p => exact (canonicalPhysicalCX_adjoint p.1 p.2).symm

theorem selectedNativeAdjointWord_length {V : Type}
    (word : List (SelectedNativeInstruction V)) :
    (selectedNativeAdjointWord word).length=word.length := by
  simp only [selectedNativeAdjointWord,List.length_map,List.length_reverse]

theorem selectedNativeAdjointWord_involutive {V : Type}
    (word : List (SelectedNativeInstruction V)) :
    selectedNativeAdjointWord (selectedNativeAdjointWord word)=word := by
  simp only [selectedNativeAdjointWord,List.map_reverse,List.reverse_reverse,List.map_map,
    Function.comp_def,selectedNativeAdjointInstruction_involutive,List.map_id']

theorem selectedNativeAdjointWord_matrix {V : Type} [Fintype V] [DecidableEq V]
    (word : List (SelectedNativeInstruction V)) :
    selectedNativeWordMatrix (selectedNativeAdjointWord word)=(selectedNativeWordMatrix word)ᴴ := by
  simp only [selectedNativeWordMatrix,operation_eq_prod,selectedNativeAdjointWord,
    List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,
    selectedNativeGate_adjoint,Matrix.conjTranspose_list_prod]

theorem selectedNativeAdjointInstruction_valid {V : Type} (g : SelectedNativeInstruction V) :
    selectedNativeValid (selectedNativeAdjointInstruction g) ↔ selectedNativeValid g := by
  cases g <;> rfl

theorem selectedNativeAdjointWord_valid {V : Type}
    (word : List (SelectedNativeInstruction V))
    (hw : ∀ g ∈ word, selectedNativeValid g) :
    ∀ g ∈ selectedNativeAdjointWord word, selectedNativeValid g := by
  intro g hg
  change g ∈ word.reverse.map selectedNativeAdjointInstruction at hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact (selectedNativeAdjointInstruction_valid f).2 (hw f (List.mem_reverse.mp hf))

theorem selectedNativeAdjointInstruction_nearest {n : ℕ}
    (g : SelectedNativeInstruction (Fin n)) :
    selectedNativeLineNearest (selectedNativeAdjointInstruction g) ↔ selectedNativeLineNearest g := by
  cases g <;> rfl

theorem selectedNativeAdjointWord_nearest {n : ℕ}
    (word : List (SelectedNativeInstruction (Fin n)))
    (hw : ∀ g ∈ word, selectedNativeLineNearest g) :
    ∀ g ∈ selectedNativeAdjointWord word, selectedNativeLineNearest g := by
  intro g hg
  change g ∈ word.reverse.map selectedNativeAdjointInstruction at hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  exact (selectedNativeAdjointInstruction_nearest f).2 (hw f (List.mem_reverse.mp hf))

theorem helperFirstLift_one {n : ℕ} :
    helperFirstLift (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)=1 := by
  have h : cleanAncillaLift (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)=1 := by
    simp only [cleanAncillaLift,Matrix.conjTranspose_one,Matrix.fromBlocks_one]
  rw [helperFirstLift,h,CircuitRelabel.relabelGate_one]

theorem helperFirstLift_adjoint {n : ℕ}
    (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    helperFirstLift Uᴴ=(helperFirstLift U)ᴴ := by
  change relabelGate (helperFirstEquiv n) (cleanAncillaLift Uᴴ)=
    relabelGate (helperFirstEquiv n) (cleanAncillaLift U)ᴴ
  congr 1
  simp only [cleanAncillaLift,Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]

def canonicalSelectedNativeWord {V : Type}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction V)) (q ε : ℚ) :
    List (SelectedNativeInstruction V) :=
  if q=0 then [] else if q<0 then selectedNativeAdjointWord (positive |q| ε)
    else positive |q| ε

theorem canonicalSelectedNativeWord_zero {V : Type}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction V)) (ε : ℚ) :
    canonicalSelectedNativeWord positive 0 ε=[] := by
  simp [canonicalSelectedNativeWord]

theorem canonicalSelectedNativeWord_neg {V : Type}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction V)) (q ε : ℚ) :
    canonicalSelectedNativeWord positive (-q) ε=
      selectedNativeAdjointWord (canonicalSelectedNativeWord positive q ε) := by
  by_cases hz : q=0
  · subst q
    simp [canonicalSelectedNativeWord,selectedNativeAdjointWord]
  · by_cases hn : q<0
    · have hp : ¬ -q<0 := by linarith
      simp [canonicalSelectedNativeWord,hz,neg_ne_zero.mpr hz,hn,hp,
        selectedNativeAdjointWord_involutive]
    · have hp : 0<q := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      have hneg : -q<0 := by linarith
      simp [canonicalSelectedNativeWord,hz,neg_ne_zero.mpr hz,hn,hneg]

theorem canonicalSelectedNativeWord_length {V : Type}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction V)) (q ε : ℚ) :
    (canonicalSelectedNativeWord positive q ε).length=
      if q=0 then 0 else (positive |q| ε).length := by
  unfold canonicalSelectedNativeWord
  split_ifs <;> simp only [List.length_nil,selectedNativeAdjointWord_length]

theorem canonicalSelectedNativeWord_valid {V : Type}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction V)) (q ε : ℚ)
    (hp : ∀ a : ℚ, 0<a → ∀ g ∈ positive a ε, selectedNativeValid g) :
    ∀ g ∈ canonicalSelectedNativeWord positive q ε, selectedNativeValid g := by
  unfold canonicalSelectedNativeWord
  split_ifs with hz hn
  · simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  · exact selectedNativeAdjointWord_valid _ (hp |q| (abs_pos.mpr hz))
  · exact hp |q| (abs_pos.mpr hz)

theorem canonicalSelectedNativeWord_nearest {n : ℕ}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction (Fin n))) (q ε : ℚ)
    (hp : ∀ a : ℚ, 0<a → ∀ g ∈ positive a ε, selectedNativeLineNearest g) :
    ∀ g ∈ canonicalSelectedNativeWord positive q ε, selectedNativeLineNearest g := by
  unfold canonicalSelectedNativeWord
  split_ifs with hz hn
  · simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  · exact selectedNativeAdjointWord_nearest _ (hp |q| (abs_pos.mpr hz))
  · exact hp |q| (abs_pos.mpr hz)

private theorem canonicalNative_exp_time_adjoint {n : ℕ}
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hX : Xᴴ= -X) (s : ℝ) :
    (NormedSpace.exp (s • X))ᴴ=NormedSpace.exp ((-s) • X) := by
  rw [← Matrix.exp_conjTranspose]
  congr 1
  simp [Matrix.conjTranspose_smul,hX,smul_neg,neg_smul]

/-- Full-phase LOCAL accuracy at positive time yields accuracy for this actual
canonical word at every rational time. The real bound can differ from the
rational request parameter; no global physical conclusion is a premise. -/
theorem canonicalSelectedNativeWord_error_bound {n : ℕ}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction (Fin (n+1))))
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hX : Xᴴ= -X)
    (q ε : ℚ) (η : ℝ) (hη : 0≤η)
    (hp : ∀ a : ℚ, 0<a →
      ‖selectedNativeWordMatrix (positive a ε)-
        helperFirstLift (NormedSpace.exp ((a : ℝ) • X))‖≤η) :
    ‖selectedNativeWordMatrix (canonicalSelectedNativeWord positive q ε)-
      helperFirstLift (NormedSpace.exp ((q : ℝ) • X))‖≤η := by
  unfold canonicalSelectedNativeWord
  split_ifs with hz hn
  · subst q
    simpa only [selectedNativeWordMatrix,operation,Rat.cast_zero,zero_smul,
      NormedSpace.exp_zero,helperFirstLift_one,sub_self,norm_zero] using hη
  · rw [selectedNativeAdjointWord_matrix]
    have he : helperFirstLift (NormedSpace.exp ((q : ℝ) • X))=
        (helperFirstLift (NormedSpace.exp (((|q| : ℚ) : ℝ) • X)))ᴴ := by
      rw [← helperFirstLift_adjoint,canonicalNative_exp_time_adjoint X hX,
        abs_of_neg hn,Rat.cast_neg,neg_neg]
    rw [he,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact hp |q| (abs_pos.mpr hz)
  · simpa only [abs_of_nonneg (le_of_not_gt hn)] using
      hp q (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz))

theorem canonicalSelectedNativeWord_error {n : ℕ}
    (positive : ℚ → ℚ → List (SelectedNativeInstruction (Fin (n+1))))
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hX : Xᴴ= -X)
    (q ε : ℚ) (hε : 0≤(ε : ℝ))
    (hp : ∀ a : ℚ, 0<a →
      ‖selectedNativeWordMatrix (positive a ε)-
        helperFirstLift (NormedSpace.exp ((a : ℝ) • X))‖≤(ε : ℝ)) :
    ‖selectedNativeWordMatrix (canonicalSelectedNativeWord positive q ε)-
      helperFirstLift (NormedSpace.exp ((q : ℝ) • X))‖≤(ε : ℝ) :=
  canonicalSelectedNativeWord_error_bound positive X hX q ε (ε : ℝ) hε hp

#print axioms selectedNativeAdjointInstruction
#print axioms selectedNativeAdjointWord
#print axioms selectedNativeAdjointInstruction_involutive
#print axioms selectedNativeGate_adjoint
#print axioms selectedNativeAdjointWord_length
#print axioms selectedNativeAdjointWord_involutive
#print axioms selectedNativeAdjointWord_matrix
#print axioms selectedNativeAdjointInstruction_valid
#print axioms selectedNativeAdjointWord_valid
#print axioms selectedNativeAdjointInstruction_nearest
#print axioms selectedNativeAdjointWord_nearest
#print axioms helperFirstLift_one
#print axioms helperFirstLift_adjoint
#print axioms canonicalSelectedNativeWord
#print axioms canonicalSelectedNativeWord_zero
#print axioms canonicalSelectedNativeWord_neg
#print axioms canonicalSelectedNativeWord_length
#print axioms canonicalSelectedNativeWord_valid
#print axioms canonicalSelectedNativeWord_nearest
#print axioms canonicalSelectedNativeWord_error_bound
#print axioms canonicalSelectedNativeWord_error
end TrotterLongRangeResearch
