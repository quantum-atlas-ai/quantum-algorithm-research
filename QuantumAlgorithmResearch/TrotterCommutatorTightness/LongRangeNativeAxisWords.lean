import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeControlledAxisError
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCanonicalNative

/-! The existing Gaussian/CX instruction language, now emitted from a single
actual root word. Logical wires are selected before each CX is lowered to
the line; a permutation of an already lowered word is not used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nativeAxisRootWord {V : Type} (target : V) (word : List (Fin 4)) :
    List (SelectedNativeInstruction V) := word.map (fun g => .inl (g,target))

theorem nativeAxisRootWord_matrix {V : Type} [Fintype V] [DecidableEq V]
    (target : V) (word : List (Fin 4)) :
    selectedNativeWordMatrix (nativeAxisRootWord target word)=
      embedOneQubit target (gaussianWordMatrix word) := by
  induction word with
  | nil => exact (embedOneQubit_one target).symm
  | cons g word ih =>
    change selectedNativeWordMatrix (nativeAxisRootWord target word)*
      embedOneQubit target (gaussianGateMatrix g)=_
    rw [ih,gaussianWordMatrix_cons,embedOneQubit_mul_same]

theorem nativeAxisRootWord_length {V : Type} (target : V) (word : List (Fin 4)) :
    (nativeAxisRootWord target word).length=word.length := by
  simp only [nativeAxisRootWord,List.length_map]

theorem nativeAxisRootWord_valid {V : Type} (target : V) (word : List (Fin 4)) :
    ∀ g ∈ nativeAxisRootWord target word, selectedNativeValid g := by
  intro g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem nativeAxisRootWord_nearest {n : ℕ} (target : Fin n) (word : List (Fin 4)) :
    ∀ g ∈ nativeAxisRootWord target word, selectedNativeLineNearest g := by
  intro g hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hg
  trivial

theorem nativeAxisRootWord_inverse {V : Type} (target : V) (word : List (Fin 4)) :
    nativeAxisRootWord target (gaussianInverseWord word)=
      selectedNativeAdjointWord (nativeAxisRootWord target word) := by
  simp only [nativeAxisRootWord,gaussianInverseWord,selectedNativeAdjointWord,
    List.map_reverse,List.map_map,Function.comp_def,selectedNativeAdjointInstruction]

/-- Exactly the two non-neighbor `cx_on_line` branches for three physical
wires; all other pairs retain their literal directed CX. -/
def nativeAxisCX3 (control target : Fin 3) : List (SelectedNativeInstruction (Fin 3)) :=
  if control=0 ∧ target=2 then
    [.inr (2,1),.inr (1,2),.inr (2,1),.inr (0,1),.inr (2,1),.inr (1,2),.inr (2,1)]
  else if control=2 ∧ target=0 then
    [.inr (0,1),.inr (1,0),.inr (0,1),.inr (2,1),.inr (0,1),.inr (1,0),.inr (0,1)]
  else [.inr (control,target)]

private def axisWires02 : Fin 2 ↪ Fin 3 where
  toFun := ![0,2]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

private def axisWires20 : Fin 2 ↪ Fin 3 where
  toFun := ![2,0]
  inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all

theorem nativeAxisCX3_matrix (control target : Fin 3) :
    selectedNativeWordMatrix (nativeAxisCX3 control target)=physicalCX control target := by
  by_cases h02 : control=0 ∧ target=2
  · rcases h02 with ⟨rfl,rfl⟩
    have hword : nativeAxisCX3 0 2=
        selectedRoutedProgram [(2,1)] axisWires02 [.inr (0,1)] := by decide
    rw [hword,selectedRoutedProgram_matrix _ (by simp)]
    change embedSelected axisWires02 (1*physicalCX (0 : Fin 2) 1)=_
    rw [one_mul]
    exact embedSelected_two_wires axisWires02 0 1 pairCnot
  · by_cases h20 : control=2 ∧ target=0
    · rcases h20 with ⟨rfl,rfl⟩
      have hword : nativeAxisCX3 2 0=
          selectedRoutedProgram [(0,1)] axisWires20 [.inr (0,1)] := by decide
      rw [hword,selectedRoutedProgram_matrix _ (by simp)]
      change embedSelected axisWires20 (1*physicalCX (0 : Fin 2) 1)=_
      rw [one_mul]
      exact embedSelected_two_wires axisWires20 0 1 pairCnot
    · simp [nativeAxisCX3,h02,h20,selectedNativeWordMatrix,operation,selectedNativeGate]

theorem nativeAxisCX3_nearest (control target : Fin 3) (hne : control≠target) :
    ∀ g ∈ nativeAxisCX3 control target, selectedNativeLineNearest g := by
  fin_cases control <;> fin_cases target <;>
    simp_all [nativeAxisCX3,selectedNativeLineNearest,Nat.dist]

theorem nativeAxisCX3_length (control target : Fin 3) (hne : control≠target) :
    (nativeAxisCX3 control target).length=
      if Nat.dist control.val target.val=1 then 1 else 7 := by
  fin_cases control <;> fin_cases target <;> simp_all [nativeAxisCX3,Nat.dist]

def nativeAxisLower3 : SelectedNativeInstruction (Fin 3) →
    List (SelectedNativeInstruction (Fin 3))
  | .inl p => [.inl p]
  | .inr p => nativeAxisCX3 p.1 p.2

def nativeAxisLowerWord3 (word : List (SelectedNativeInstruction (Fin 3))) :
    List (SelectedNativeInstruction (Fin 3)) := word.flatMap nativeAxisLower3

theorem nativeAxisLower3_matrix (g : SelectedNativeInstruction (Fin 3)) :
    selectedNativeWordMatrix (nativeAxisLower3 g)=selectedNativeGate g := by
  cases g with
  | inl _ => simp [nativeAxisLower3,selectedNativeWordMatrix,operation]
  | inr p => exact nativeAxisCX3_matrix p.1 p.2

theorem nativeAxisLowerWord3_matrix (word : List (SelectedNativeInstruction (Fin 3))) :
    selectedNativeWordMatrix (nativeAxisLowerWord3 word)=selectedNativeWordMatrix word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    change selectedNativeWordMatrix (nativeAxisLower3 g++nativeAxisLowerWord3 word)=_
    rw [selectedNativeWordMatrix_append,ih,nativeAxisLower3_matrix]
    rfl

theorem nativeAxisLowerWord3_nearest (word : List (SelectedNativeInstruction (Fin 3)))
    (hw : ∀ g ∈ word, selectedNativeValid g) :
    ∀ g ∈ nativeAxisLowerWord3 word, selectedNativeLineNearest g := by
  intro g hg
  obtain ⟨f,hf,hg⟩ := List.mem_flatMap.mp hg
  cases f with
  | inl p =>
    have he : g=Sum.inl p := List.mem_singleton.mp hg
    subst g
    trivial
  | inr p => exact nativeAxisCX3_nearest p.1 p.2 (hw _ hf) g hg

/-- Canonical controls are in ascending order, followed by the target. -/
def nativeAxisWires3 (target : Fin 3) : Equiv.Perm (Fin 3) :=
  if target=0 then (Equiv.swap 0 1).trans (Equiv.swap 0 2)
  else if target=1 then Equiv.swap 1 2 else Equiv.refl _

theorem nativeAxisWires3_target (target : Fin 3) : nativeAxisWires3 target 2=target := by
  fin_cases target <;> decide

theorem nativeAxisWires3_controls (target : Fin 3) :
    (nativeAxisWires3 target 0).val < (nativeAxisWires3 target 1).val ∧
    nativeAxisWires3 target 0≠target ∧ nativeAxisWires3 target 1≠target := by
  fin_cases target <;> decide

def nativeAxisWordChoice (b : Bool) (word : List (Fin 4)) : List (Fin 4) :=
  if b then word else gaussianInverseWord word

def nativeAxisTwoLogical (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    List (SelectedNativeInstruction (Fin 3)) :=
  nativeAxisRootWord 2 word++[.inr (1,2)]++
  nativeAxisRootWord 2 (nativeAxisWordChoice (decide (s.2=0)) word)++[.inr (0,2)]++
  nativeAxisRootWord 2 (nativeAxisWordChoice (decide (s.1=s.2)) word)++[.inr (1,2)]++
  nativeAxisRootWord 2 (nativeAxisWordChoice (decide (s.1=0)) word)++[.inr (0,2)]

theorem nativeAxisWordChoice_matrix (b : Bool) (word : List (Fin 4)) :
    gaussianWordMatrix (nativeAxisWordChoice b word)=
      if b then gaussianWordMatrix word else (gaussianWordMatrix word)ᴴ := by
  cases b <;> simp [nativeAxisWordChoice,gaussianWordMatrix_inverse]

theorem nativeAxisTwoLogical_matrix (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoLogical word s)=
      controlledAxisTwoSchedule (gaussianWordMatrix word) s := by
  simp only [nativeAxisTwoLogical,selectedNativeWordMatrix_append,nativeAxisRootWord_matrix,
    nativeAxisWordChoice_matrix,decide_eq_true_eq]
  simp only [selectedNativeWordMatrix,operation,selectedNativeGate,Matrix.one_mul,
    controlledAxisTwoSchedule,controlledAxisTwoFactors,id_eq,Matrix.mul_assoc]

theorem nativeAxisTwoLogical_valid (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    ∀ g ∈ nativeAxisTwoLogical word s, selectedNativeValid g := by
  intro g hg
  simp only [nativeAxisTwoLogical,List.mem_append,List.mem_singleton] at hg
  rcases hg with ((((((h|h)|h)|h)|h)|h)|h)|h
  all_goals first
    | exact nativeAxisRootWord_valid _ _ g h
    | subst g; norm_num [selectedNativeValid,Fin.ext_iff]

def nativeAxisTwoProgram (target : Fin 3) (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    List (SelectedNativeInstruction (Fin 3)) :=
  nativeAxisLowerWord3 ((nativeAxisTwoLogical word s).map
    (selectedNativeMap (nativeAxisWires3 target).toEmbedding))

theorem nativeAxisTwoProgram_matrix (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoProgram target word s)=
      embedSelected (nativeAxisWires3 target).toEmbedding
        (controlledAxisTwoSchedule (gaussianWordMatrix word) s) := by
  rw [nativeAxisTwoProgram,nativeAxisLowerWord3_matrix,selectedNativeWordMatrix_mapped,
    nativeAxisTwoLogical_matrix]

theorem nativeAxisTwoProgram_error (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    ‖selectedNativeWordMatrix (nativeAxisTwoProgram target word s)-
      embedSelected (nativeAxisWires3 target).toEmbedding (controlledAxisTwoTarget s (B^4))‖≤4*e := by
  rw [nativeAxisTwoProgram_matrix,embedSelected_norm_error]
  exact controlledAxisTwoSchedule_error _ B s e (gaussianWordMatrix_unitary word) hB haxis he

theorem nativeAxisTwoProgram_nearest (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    ∀ g ∈ nativeAxisTwoProgram target word s, selectedNativeLineNearest g := by
  apply nativeAxisLowerWord3_nearest
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have hv := nativeAxisTwoLogical_valid word s f hf
  cases f with
  | inl p => trivial
  | inr p =>
    change nativeAxisWires3 target p.1≠nativeAxisWires3 target p.2
    exact fun he => hv ((nativeAxisWires3 target).injective he)

theorem nativeAxisTwoProgram_unitary (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    selectedNativeWordMatrix (nativeAxisTwoProgram target word s) ∈
      Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ :=
  selectedNativeWordMatrix_unitary _ (fun g hg =>
    selectedNativeLineNearest_valid g (nativeAxisTwoProgram_nearest target word s g hg))

private theorem nativeAxisRootWord_mapped (e : Equiv.Perm (Fin 3)) (t : Fin 3)
    (word : List (Fin 4)) :
    (nativeAxisRootWord t word).map (selectedNativeMap e.toEmbedding)=
      nativeAxisRootWord (e t) word := by
  simp only [nativeAxisRootWord,List.map_map,Function.comp_def,selectedNativeMap]
  rfl

private theorem nativeAxisRootWord_lowered (t : Fin 3) (word : List (Fin 4)) :
    nativeAxisLowerWord3 (nativeAxisRootWord t word)=nativeAxisRootWord t word := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    change .inl (g,t)::nativeAxisLowerWord3 (nativeAxisRootWord t word)=_
    rw [ih]
    rfl

theorem nativeAxisTwoProgram_expansion (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    nativeAxisTwoProgram target word s=
      nativeAxisRootWord target word++nativeAxisCX3 (nativeAxisWires3 target 1) target++
      nativeAxisRootWord target (nativeAxisWordChoice (decide (s.2=0)) word)++
        nativeAxisCX3 (nativeAxisWires3 target 0) target++
      nativeAxisRootWord target (nativeAxisWordChoice (decide (s.1=s.2)) word)++
        nativeAxisCX3 (nativeAxisWires3 target 1) target++
      nativeAxisRootWord target (nativeAxisWordChoice (decide (s.1=0)) word)++
        nativeAxisCX3 (nativeAxisWires3 target 0) target := by
  simp only [nativeAxisTwoProgram,nativeAxisTwoLogical,List.map_append,
    nativeAxisRootWord_mapped,List.map_cons,List.map_nil,selectedNativeMap]
  simp only [nativeAxisLowerWord3,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,nativeAxisLower3]
  simp only [show ∀ t w, (nativeAxisRootWord t w).flatMap nativeAxisLower3=
      nativeAxisRootWord t w from nativeAxisRootWord_lowered,
    Equiv.toEmbedding_apply,nativeAxisWires3_target]

theorem nativeAxisWordChoice_length (b : Bool) (word : List (Fin 4)) :
    (nativeAxisWordChoice b word).length=word.length := by
  cases b <;> simp [nativeAxisWordChoice,gaussianInverseWord_length]

/-- Middle target uses four adjacent CXs; either edge target uses two
one-CX calls and two seven-CX routes. All Gaussian letters are charged. -/
theorem nativeAxisTwoProgram_length (target : Fin 3) (word : List (Fin 4))
    (s : Fin 2 × Fin 2) :
    (nativeAxisTwoProgram target word s).length=
      4*word.length+(if target=1 then 4 else 16) := by
  rw [nativeAxisTwoProgram_expansion]
  simp only [List.length_append,nativeAxisRootWord_length,nativeAxisWordChoice_length]
  fin_cases target <;> simp [nativeAxisWires3,nativeAxisCX3,Equiv.swap_apply_def] <;> omega

def nativeAxisTwoSignedProgram (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    List (SelectedNativeInstruction (Fin 3)) :=
  if negative then selectedNativeAdjointWord (nativeAxisTwoProgram target word s)
  else nativeAxisTwoProgram target word s

theorem nativeAxisTwoSignedProgram_error (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) (B : Matrix (Fin 2) (Fin 2) ℂ) (e : ℝ)
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (haxis : axisScheduleX*B*axisScheduleX=Bᴴ) (he : ‖gaussianWordMatrix word-B‖≤e) :
    let T := embedSelected (nativeAxisWires3 target).toEmbedding (controlledAxisTwoTarget s (B^4))
    ‖selectedNativeWordMatrix (nativeAxisTwoSignedProgram negative target word s)-
      (if negative then Tᴴ else T)‖≤4*e := by
  dsimp only
  cases negative
  · exact nativeAxisTwoProgram_error target word s B e hB haxis he
  · change ‖selectedNativeWordMatrix (selectedNativeAdjointWord _)-_ᴴ‖≤_
    rw [selectedNativeAdjointWord_matrix,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
    exact nativeAxisTwoProgram_error target word s B e hB haxis he

theorem nativeAxisTwoSignedProgram_nearest (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    ∀ g ∈ nativeAxisTwoSignedProgram negative target word s, selectedNativeLineNearest g := by
  cases negative
  · exact nativeAxisTwoProgram_nearest target word s
  · exact selectedNativeAdjointWord_nearest _ (nativeAxisTwoProgram_nearest target word s)

theorem nativeAxisTwoSignedProgram_length (negative : Bool) (target : Fin 3)
    (word : List (Fin 4)) (s : Fin 2 × Fin 2) :
    (nativeAxisTwoSignedProgram negative target word s).length=
      4*word.length+(if target=1 then 4 else 16) := by
  cases negative
  · exact nativeAxisTwoProgram_length target word s
  · exact (selectedNativeAdjointWord_length _).trans (nativeAxisTwoProgram_length target word s)

#print axioms nativeAxisRootWord
#print axioms nativeAxisRootWord_matrix
#print axioms nativeAxisRootWord_length
#print axioms nativeAxisRootWord_valid
#print axioms nativeAxisRootWord_nearest
#print axioms nativeAxisRootWord_inverse
#print axioms nativeAxisCX3
#print axioms nativeAxisCX3_matrix
#print axioms nativeAxisCX3_nearest
#print axioms nativeAxisCX3_length
#print axioms nativeAxisLower3
#print axioms nativeAxisLowerWord3
#print axioms nativeAxisLower3_matrix
#print axioms nativeAxisLowerWord3_matrix
#print axioms nativeAxisLowerWord3_nearest
#print axioms nativeAxisWires3
#print axioms nativeAxisWires3_target
#print axioms nativeAxisWires3_controls
#print axioms nativeAxisWordChoice
#print axioms nativeAxisTwoLogical
#print axioms nativeAxisWordChoice_matrix
#print axioms nativeAxisTwoLogical_matrix
#print axioms nativeAxisTwoLogical_valid
#print axioms nativeAxisTwoProgram
#print axioms nativeAxisTwoProgram_matrix
#print axioms nativeAxisTwoProgram_error
#print axioms nativeAxisTwoProgram_nearest
#print axioms nativeAxisTwoProgram_unitary
#print axioms nativeAxisTwoProgram_expansion
#print axioms nativeAxisWordChoice_length
#print axioms nativeAxisTwoProgram_length
#print axioms nativeAxisTwoSignedProgram
#print axioms nativeAxisTwoSignedProgram_error
#print axioms nativeAxisTwoSignedProgram_nearest
#print axioms nativeAxisTwoSignedProgram_length
end TrotterLongRangeResearch
