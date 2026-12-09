import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanDAGThresholdShift
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAddition
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
# An actual controlled constant-addition producer

The original low w data bits and final control bit feed one shared constant
ripple adder and one actual mux. Every output is a real graph selector. The
compiled XOR word accepts arbitrary output bits and restores all graph work.
The arithmetic inverse is proved from these produced bits. The final
compute/swap/inverse-XOR placement is defined and charged separately below;
its clean in-place execution is a further wire-transport obligation.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ControlledConstAdd
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

abbrev addNodes (w : ℕ) := (0+w)+(5*w+1)
abbrev nodes (w : ℕ) := addNodes w+3*w
abbrev width (w : ℕ) := (w+1)+nodes w+w

def dataSource (w : ℕ) (j : Fin w) : Fin ((w+1)+0) := j.castSucc

def addGraph (w C : ℕ) : BooleanDAG (w+1) (addNodes w) :=
  booleanDAGConstAdder (.nil : BooleanDAG (w+1) 0) w (dataSource w)
    (booleanWordEncode w C)

def addOutput (w : ℕ) : Fin (w+1) → Fin ((w+1)+addNodes w) :=
  booleanDAGConstAdderSelect (w+1) 0 w (dataSource w)

def oldWire (w : ℕ) (j : Fin (w+1)) : Fin ((w+1)+addNodes w) :=
  Fin.castLE (Nat.le_add_right _ _) j

def muxSource (w : ℕ) : Fin (2*w+1) → Fin ((w+1)+addNodes w) := fun i =>
  if hi : i.val < w then addOutput w (⟨i.val,hi⟩ : Fin w).castSucc
  else if hi' : i.val < 2*w then
    oldWire w (⟨i.val-w,by omega⟩ : Fin w).castSucc
  else oldWire w (Fin.last w)

def graph (w C : ℕ) : BooleanDAG (w+1) (nodes w) :=
  Qatlib.Concepts.MatrixAccess.RitzPipeline.booleanDAGSplice (addGraph w C) (muxSource w) (booleanWordMuxDAG w)

def output (w : ℕ) (j : Fin w) : Fin ((w+1)+nodes w) :=
  booleanSpliceSource (muxSource w) (booleanWordMuxSelect w j)

def lowSum (w C : ℕ) (z : Reg (w+1)) : Reg w :=
  fun j => booleanDAGValue (addGraph w C) z (addOutput w j.castSucc)

def result (w C : ℕ) (z : Reg (w+1)) : Reg w :=
  fun j => booleanDAGValue (graph w C) z (output w j)

def apply (w C : ℕ) (control : Bool) (x : Reg w) : Reg w :=
  result w C (Fin.snoc x control)

private theorem input_value {M K : ℕ} (g : BooleanDAG M K) (z : Reg M) (j : Fin M) :
    booleanDAGValue g z (Fin.castLE (Nat.le_add_right _ _) j) = z j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    have he : (Fin.castLE (Nat.le_add_right M (n+1)) j : Fin (M+(n+1))) =
        (Fin.castLE (Nat.le_add_right M n) j).castSucc := Fin.ext rfl
    rw [he]
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem mux_input (w C : ℕ) (z : Reg (w+1)) :
    (fun i => booleanDAGValue (addGraph w C) z (muxSource w i)) =
      booleanWordMuxInput w (lowSum w C z) (Fin.init z) (z (Fin.last w)) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have h0 : ¬2*w < w := by omega
    simp only [muxSource,Fin.val_last,dif_neg h0,dif_neg (Nat.lt_irrefl _),
      oldWire,input_value,booleanWordMuxInput,Fin.snoc_last]
  · by_cases hi : i.val < w
    · simp only [muxSource,Fin.val_castSucc,dif_pos hi,booleanWordMuxInput,
        Fin.snoc_castSucc,booleanWordAdderInput,lowSum]
    · have hi' : i.val < 2*w := i.isLt
      simp only [muxSource,Fin.val_castSucc,dif_neg hi,dif_pos hi',oldWire,
        input_value,booleanWordMuxInput,Fin.snoc_castSucc,booleanWordAdderInput,Fin.init]

/-- The produced bits select the actual modular sum exactly when the original
control is true. The raw original input bits remain available. -/
theorem result_mux (w C : ℕ) (z : Reg (w+1)) :
    result w C z = if z (Fin.last w) then lowSum w C z else Fin.init z := by
  calc
    result w C z = booleanWordMuxResult w (lowSum w C z) (Fin.init z)
        (z (Fin.last w)) := by
      funext j
      unfold result graph output
      rw [Qatlib.Concepts.MatrixAccess.RitzPipeline.boolean_dag_splice_value,mux_input]
      rfl
    _ = _ := boolean_word_mux_value _ _ _ _

theorem lowSum_value (w C : ℕ) (z : Reg (w+1)) :
    booleanWordLSBValue w (lowSum w C z) =
      (booleanWordLSBValue w (Fin.init z)+C) % 2^w := by
  have h := (boolean_dag_const_adder (.nil : BooleanDAG (w+1) 0) w (dataSource w)
    (booleanWordEncode w C) z (fun _ => false)).2.2.1
  have hx : (fun i : Fin w => z (dataSource w i)) = Fin.init z := rfl
  unfold lowSum addGraph addOutput
  simpa only [booleanDAGValue,hx,
    boolean_word_encode_value,Nat.add_mod_mod] using h

/-- Decoding the real output uses no supplied sum or range promise. -/
theorem apply_value (w C : ℕ) (control : Bool) (x : Reg w) :
    booleanWordLSBValue w (apply w C control x) =
      if control then (booleanWordLSBValue w x+C) % 2^w else booleanWordLSBValue w x := by
  unfold apply
  rw [result_mux]
  simp only [Fin.snoc_last,Fin.init_snoc]
  cases control
  · rfl
  · simpa only [Fin.init_snoc,ite_true] using lowSum_value w C (Fin.snoc x true)

theorem apply_false (w C : ℕ) (x : Reg w) : apply w C false x = x := by
  simp only [apply,result_mux,Fin.snoc_last,Bool.false_eq_true,if_false,Fin.init_snoc]

private theorem lsb_injective (w : ℕ) : Function.Injective (booleanWordLSBValue w) := by
  intro x y h
  have hf := (bitVecEquiv w).injective (Fin.ext h)
  funext i
  simpa only [Fin.rev_rev] using congrFun hf (Fin.rev i)

/-- This constant is allowed to equal 2^w; the actual word encoder reduces it
modulo 2^w. This includes w=0 and constants divisible by the modulus. -/
def inverseConstant (w C : ℕ) : ℕ := 2^w-C % 2^w

/-- The inverse-function word is another actual instance of the same producer. -/
theorem apply_inverse_left (w C : ℕ) (control : Bool) (x : Reg w) :
    apply w (inverseConstant w C) control (apply w C control x) = x := by
  cases control
  · rw [apply_false,apply_false]
  · apply lsb_injective w
    rw [apply_value,apply_value]
    simp only [if_true]
    have hC : C % 2^w+(2^w-C % 2^w) = 2^w :=
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w)))
    have hx : booleanWordLSBValue w x < 2^w := (bitVecEquiv w _).isLt
    unfold inverseConstant
    rw [← Nat.add_mod_mod (booleanWordLSBValue w x) C (2^w),Nat.mod_add_mod,
      Nat.add_assoc,hC,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

noncomputable def steps (w C : ℕ) : List (ReflectionGate (width w)) :=
  booleanDAGSteps (graph w C) (output w)

def input (w : ℕ) (control : Bool) (x y : Reg w) : Reg (width w) :=
  booleanDAGInput (w+1) (nodes w) w (Fin.snoc x control) y

/-- Full raw-control/data execution with dirty XOR output and clean graph
work. This is the actual native gate list, not a function oracle. -/
theorem basis (w C : ℕ) (control : Bool) (x y : Reg w) :
    Run 1 (reflectionCompile (steps w C)) (Qatlib.Foundations.PureStateMath.Ket (input w control x y)) =
      Qatlib.Foundations.PureStateMath.Ket (input w control x (fun j => y j ^^ apply w C control x j)) := by
  unfold steps input apply result
  have h := boolean_dag_basis (graph w C) (output w) (Fin.snoc x control) y
  unfold Qatlib.Concepts.MatrixAccess.RitzPipeline.booleanDAGOutput at h
  exact h

theorem resources (w C : ℕ) :
    reflectionLegal (steps w C) ∧ (steps w C).length ≤ 271*w+30 ∧
      QueryCount (reflectionCompile (steps w C)) = 0 ∧
      GateCount (reflectionCompile (steps w C)) = (steps w C).length ∧
      reflectionProgramMatrix (steps w C) ∈ Matrix.unitaryGroup (Reg (width w)) ℂ ∧
      width w = 11*w+2 := by
  have h := boolean_dag_resources (graph w C) (output w)
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2,reflectionProgramMatrix_unitary _ h.1,?_⟩
  · have hb := h.2.1
    change (steps w C).length ≤ 30*nodes w+w at hb
    dsimp only [nodes,addNodes] at hb
    omega
  · dsimp only [width,nodes,addNodes]
    omega

def dataWire (w : ℕ) (j : Fin w) : Fin (width w) :=
  ⟨j.val,by have := j.isLt; dsimp only [width,nodes,addNodes]; omega⟩

def outputWire (w : ℕ) (j : Fin w) : Fin (width w) :=
  ⟨w+1+nodes w+j.val,by have := j.isLt; dsimp only [width]; omega⟩

private noncomputable def swapFor (w : ℕ) (js : List (Fin w)) :
    List (ReflectionGate (width w)) :=
  (js.map (fun j => knownSwapSteps (dataWire w j) (outputWire w j))).flatten

noncomputable def swapSteps (w : ℕ) : List (ReflectionGate (width w)) :=
  swapFor w (List.finRange w)

private theorem swapFor_resources (w : ℕ) (js : List (Fin w)) :
    reflectionLegal (swapFor w js) ∧ (swapFor w js).length ≤ 3*js.length := by
  induction js with
  | nil => simp [swapFor,reflectionLegal]
  | cons j js ih =>
    have h := knownSwapSteps_spec (dataWire w j) (outputWire w j)
    constructor
    · simpa only [swapFor,List.map_cons,List.flatten_cons,reflectionLegal_append] using
        And.intro h.1 ih.1
    · change (knownSwapSteps (dataWire w j) (outputWire w j) ++ swapFor w js).length ≤
        3*(js.length+1)
      rw [List.length_append]
      omega

/-- The proposed in-place word uses actual bit swaps between the complete
data and output banks, followed by the actual inverse-function XOR producer. -/
noncomputable def inPlaceSteps (w C : ℕ) : List (ReflectionGate (width w)) :=
  steps w C ++ swapSteps w ++ steps w (inverseConstant w C)

/-- These resources concern the emitted full list. Its clean in-place basis
identity still requires the full swap-bank readback, not just this bound. -/
theorem inPlace_resources (w C : ℕ) :
    reflectionLegal (inPlaceSteps w C) ∧ (inPlaceSteps w C).length ≤ 545*w+60 ∧
      QueryCount (reflectionCompile (inPlaceSteps w C)) = 0 ∧
      GateCount (reflectionCompile (inPlaceSteps w C)) = (inPlaceSteps w C).length ∧
      reflectionProgramMatrix (inPlaceSteps w C) ∈ Matrix.unitaryGroup (Reg (width w)) ℂ := by
  have hf := resources w C
  have hi := resources w (inverseConstant w C)
  have hs : reflectionLegal (swapSteps w) ∧ (swapSteps w).length ≤ 3*w := by
    simpa only [swapSteps,List.length_finRange] using swapFor_resources w (List.finRange w)
  have hl : reflectionLegal (inPlaceSteps w C) := by
    rw [inPlaceSteps,reflectionLegal_append,reflectionLegal_append]
    exact ⟨⟨hf.1,hs.1⟩,hi.1⟩
  refine ⟨hl,?_,queryCount_reflectionCompile _,gateCount_reflectionCompile _,
    reflectionProgramMatrix_unitary _ hl⟩
  simp only [inPlaceSteps,List.length_append]
  have hfb := hf.2.1
  have hib := hi.2.1
  omega

end QuantumAlgorithmResearch.RitzQuantumAccess.ControlledConstAdd
