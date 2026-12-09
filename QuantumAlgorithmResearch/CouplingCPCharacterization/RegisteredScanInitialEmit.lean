import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanConfiguredInitialRepeatBits
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

/-! An explicit runtime Plan generates the original initial envelope from its
natural fields. Only fixed framing bits are Plan literals; neither a supplied
config bit string nor the completed request is hidden in a literal. The input
still contains all W/ws/V fields. Constructing this Plan from source DAGs is
a separate obligation, as is executing the quantum event returned later. -/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialEmit
set_option autoImplicit false

variable {N : ℕ}

def natPlan (n : ℕ) : Plan := .emitNat (.literal n)

def recordPlan (g : FiniteGateCode) : Plan :=
  .append (natPlan (RegisteredScanGateRecord.tag g))
    (.append (natPlan (RegisteredScanGateRecord.first g))
      (match RegisteredScanGateRecord.second g with
       | none => .literal []
       | some b => natPlan b))

def wordPlan : List FiniteGateCode → Plan
  | [] => natPlan 5
  | g :: gs => .append (recordPlan g) (wordPlan gs)

def wiresPlan : List ℕ → Plan
  | [] => .literal [false]
  | w :: ws => .append (.literal [true]) (.append (natPlan w) (wiresPlan ws))

def configPlan (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) : Plan :=
  .append (natPlan N)
    (.append (wordPlan W) (.append (wiresPlan (ws.map Fin.val)) (wordPlan V)))

/-- The counter is runtime data, including zero. The raw controller consumes
the reversal of this envelope; its reversal is paid by a separate machine. -/
def plan (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : Plan :=
  .append (.literal [false,true,true,true])
    (.append (natPlan j) (.append (.literal [false]) (configPlan W ws V)))

theorem emit_natPlan (n : ℕ) : emit [] 0 [] (natPlan n) = natBits n := rfl

theorem emit_recordPlan (g : FiniteGateCode) :
    emit [] 0 [] (recordPlan g) = RegisteredScanGateRecord.bits g := by
  cases g <;> simp [recordPlan,natPlan,emit,value,RegisteredScanGateRecord.bits,
    RegisteredScanGateRecord.tag,RegisteredScanGateRecord.first,RegisteredScanGateRecord.second]

theorem emit_wordPlan (gs : List FiniteGateCode) :
    emit [] 0 [] (wordPlan gs) = RegisteredScanControlBits.word gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [wordPlan,emit,emit_recordPlan,ih,RegisteredScanControlBits.word_cons]

theorem emit_wiresPlan (ws : List ℕ) :
    emit [] 0 [] (wiresPlan ws) = RegisteredScanControlBits.natList ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wiresPlan,emit,emit_natPlan,ih,RegisteredScanControlBits.natList,List.append_assoc]

theorem emit_configPlan (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) :
    emit [] 0 [] (configPlan W ws V) = RegisteredScanConfiguredGate.configBits W ws V := by
  simp only [configPlan,emit,emit_natPlan,emit_wordPlan,emit_wiresPlan,
    RegisteredScanConfiguredGate.configBits,List.append_assoc]

theorem initial_state (j : ℕ) :
    RegisteredScanControlBits.state (RegisteredScanController.initial j : RegisteredScanController.State N) =
      [false,true,true,true] ++ natBits j ++ [false] := rfl

/-- Every emitted bit is the original envelope bit, not merely a decoded value. -/
theorem emit_plan (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    emit [] 0 [] (plan W ws V j) =
      RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j) := by
  simp only [plan,emit,emit_natPlan,emit_configPlan,
    RegisteredScanConfiguredGate.envelope,initial_state,List.append_assoc]

/-- Actual tape syntax for the fixed Frozen emitter: Plan, empty public table,
and precision zero. The Plan itself contains the complete natural fields. -/
def input (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : Bits :=
  emitterInput (plan W ws V j) [] 0

/-- The original expanded emitter work and the entire raw input are charged. -/
def budget (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : ℕ :=
  1+(input W ws V j).length+
    (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length+
    work [] 0 [] (plan W ws V j)

theorem budget_pos (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) : 1 ≤ budget W ws V j := by
  unfold budget
  omega

theorem envelope_le_budget (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    1+(RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length ≤
      budget W ws V j := by
  unfold budget
  omega

theorem counter_config_le_budget (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    1+(RegisteredScanConfiguredGate.configBits W ws V).length+(natBits j).length ≤
      budget W ws V j := by
  have h := envelope_le_budget W ws V j
  simp only [RegisteredScanConfiguredGate.envelope,initial_state,List.length_append,
    List.length_cons,List.length_nil] at h
  omega

private theorem nat_length_pos (n : ℕ) : 1≤(natBits n).length := by
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits_length]
  omega

private theorem record_length_ge (g : FiniteGateCode) :
    2≤(RegisteredScanGateRecord.bits g).length := by
  rw [RegisteredScanGateRecord.bits_length]
  split <;> omega

private theorem work_recordPlan (g : FiniteGateCode) :
    work [] 0 [] (recordPlan g) = (RegisteredScanGateRecord.bits g).length+5 := by
  cases g <;> simp [recordPlan,natPlan,work,value,RegisteredScanGateRecord.bits,
    RegisteredScanGateRecord.tag,RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,
    List.length_append] <;> omega

private theorem bits_recordPlan (g : FiniteGateCode) :
    (planBits (recordPlan g)).length ≤ (RegisteredScanGateRecord.bits g).length+32 := by
  have h0 : (natBits 0).length=1 := rfl
  have h2 : (natBits 2).length=5 := rfl
  have h5 : (natBits 5).length=7 := rfl
  cases g <;> simp [recordPlan,natPlan,planBits,scalarBits,framed,
    RegisteredScanGateRecord.bits,RegisteredScanGateRecord.tag,
    RegisteredScanGateRecord.first,RegisteredScanGateRecord.second,h0,h2,h5] <;> omega

private theorem work_wordPlan (gs : List FiniteGateCode) :
    work [] 0 [] (wordPlan gs) = (RegisteredScanControlBits.word gs).length+6*gs.length+1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [wordPlan,work,work_recordPlan,ih,RegisteredScanControlBits.word_cons,
      List.length_append,List.length_cons]
    omega

private theorem bits_wordPlan (gs : List FiniteGateCode) :
    (planBits (wordPlan gs)).length ≤ (RegisteredScanControlBits.word gs).length+39*gs.length+6 := by
  have h5 : (natBits 5).length=7 := rfl
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg := bits_recordPlan g
    simp only [wordPlan,planBits,List.length_append,h5,
      RegisteredScanControlBits.word_cons,List.length_cons] at *
    omega

private theorem work_wiresPlan (ws : List ℕ) :
    work [] 0 [] (wiresPlan ws) = (RegisteredScanControlBits.natList ws).length+4*ws.length+1 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wiresPlan,work,natPlan,value,ih,RegisteredScanControlBits.natList,
      List.length_append,List.length_cons,List.length_nil]
    omega

private theorem bits_wiresPlan (ws : List ℕ) :
    (planBits (wiresPlan ws)).length = (RegisteredScanControlBits.natList ws).length+24*ws.length+4 := by
  have h0 : (natBits 0).length=1 := rfl
  have h1 : (natBits 1).length=3 := rfl
  have h2 : (natBits 2).length=5 := rfl
  have h5 : (natBits 5).length=7 := rfl
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wiresPlan,natPlan,planBits,scalarBits,framed,List.length_append,
      List.length_cons,List.length_nil,h0,h1,h2,h5,ih,RegisteredScanControlBits.natList]
    omega

private theorem word_length_ge (gs : List FiniteGateCode) :
    2*gs.length+7≤(RegisteredScanControlBits.word gs).length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg := record_length_ge g
    rw [RegisteredScanControlBits.word_cons,List.length_append,List.length_cons]
    omega

private theorem wires_length_ge (ws : List ℕ) :
    2*ws.length+1≤(RegisteredScanControlBits.natList ws).length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have hw := nat_length_pos w
    simp only [RegisteredScanControlBits.natList,List.length_append,List.length_cons,List.length_nil]
    omega

/-- Expanded emitter work is linear in the literal envelope and its records;
there is no unbounded repeat or oracle operation inside this Plan. -/
theorem work_plan (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    work [] 0 [] (plan W ws V j) =
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length+
      6*(W.length+V.length)+4*ws.length+13 := by
  simp only [plan,configPlan,work,natPlan,value,work_wordPlan,work_wiresPlan,
    RegisteredScanConfiguredGate.envelope,initial_state,RegisteredScanConfiguredGate.configBits,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  omega

/-- The input pays for the complete Plan syntax and every natural field. -/
theorem input_length_le (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    (input W ws V j).length ≤
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length+
      39*(W.length+V.length)+24*ws.length+84 := by
  have hW := bits_wordPlan W
  have hV := bits_wordPlan V
  have h0 : (natBits 0).length=1 := rfl
  have h1 : (natBits 1).length=3 := rfl
  have h2 : (natBits 2).length=5 := rfl
  have h4 : (natBits 4).length=7 := rfl
  have h5 : (natBits 5).length=7 := rfl
  simp only [input,emitterInput,plan,configPlan,natPlan,planBits,scalarBits,framed,
    List.length_append,List.length_cons,List.length_nil,List.flatMap_nil,List.length_map,
    h0,h1,h2,h4,h5,bits_wiresPlan,RegisteredScanConfiguredGate.envelope,initial_state,
    RegisteredScanConfiguredGate.configBits]
  omega

private theorem envelope_length_ge (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    2*(W.length+V.length)+2*ws.length+22 ≤
      (RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length := by
  have hW := word_length_ge W
  have hV := word_length_ge V
  have hw := wires_length_ge (ws.map Fin.val)
  have hN := nat_length_pos N
  have hj := nat_length_pos j
  simp only [List.length_map] at hw
  simp only [RegisteredScanConfiguredGate.envelope,initial_state,RegisteredScanConfiguredGate.configBits,
    List.length_append,List.length_cons,List.length_nil]
  omega

/-- Even the charged expanded-work term is bounded by the original output
size. This bounds the serializer; it does not bound source-DAG construction. -/
theorem budget_le_envelope (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (j : ℕ) :
    budget W ws V j ≤
      26*(RegisteredScanConfiguredGate.envelope W ws V (RegisteredScanController.initial j)).length := by
  have hi := input_length_le W ws V j
  have hw := work_plan W ws V j
  have hl := envelope_length_ge W ws V j
  unfold budget
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanInitialEmit
