import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGScan
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Full-position source scanner and its actual fixed-gate word. The classical
return-value specification follows from the constructed DAG. Legality, coherent
execution and gate counts all consume that same graph, including every call. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open GrandDAGBlock
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace GrandDAGScan
variable {m b R J : ℕ}
local notation "Wire" => GrandScanWire b R J

theorem hit_congr (pre : Preimage b R J) (v w : Wire → Bool)
    (hi : ∀ i, v (.input i) = w (.input i))
    (hm : ∀ i, v (.image i) = w (.image i)) (j : Fin (2^J)) :
    hit pre v j = hit pre w j := by
  have h : preInput v j = preInput w j := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun _ => by simp [preInput]) i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k
    · simpa only [preInput, Fin.addCases_left] using hm _
    · simpa only [preInput, Fin.addCases_left, Fin.addCases_right] using hi _
  simp [hit, h, hi]

@[simp] theorem hit_step (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (j k : Fin (2^J)) (x : Reg m) :
    hit pre ((step g pre j).value x) k = hit pre (g.value x) k :=
  hit_congr pre _ _ (value_step_input g pre j x) (value_step_image g pre j x) k

def loop (g : GrandDAGBlock m Wire) (pre : Preimage b R J) :
    List (Fin (2^J)) → GrandDAGBlock m Wire
  | [] => g
  | j :: js => loop (step g pre j) pre js

@[simp] theorem value_loop_input (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (js : List (Fin (2^J))) (x : Reg m) (i : Fin (b+R)) :
    (loop g pre js).value x (.input i) = g.value x (.input i) := by
  induction js generalizing g with
  | nil => rfl
  | cons j js ih => simp [loop, ih, value_step_input]

@[simp] theorem value_loop_image (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (js : List (Fin (2^J))) (x : Reg m) (i : Fin b) :
    (loop g pre js).value x (.image i) = g.value x (.image i) := by
  induction js generalizing g with
  | nil => rfl
  | cons j js ih => simp [loop, ih, value_step_image]

theorem value_loop_rank (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (js : List (Fin (2^J))) (x : Reg m) (i : Fin J) :
    (loop g pre js).value x (.rank i) =
      (g.value x (.rank i) || js.any (fun j => hit pre (g.value x) j && j.val.testBit i.val)) := by
  induction js generalizing g with
  | nil => simp [loop]
  | cons j js ih => simp [loop, ih, value_step_rank, Bool.or_assoc]

theorem nodes_loop (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (js : List (Fin (2^J))) :
    (loop g pre js).nodes ≤ g.nodes+js.length*(pre.nodes+3*b+4+3*J) := by
  induction js generalizing g with
  | nil => simp [loop]
  | cons j js ih =>
    have h := ih (step g pre j)
    have hs := nodes_step g pre j
    simp only [loop, List.length_cons, Nat.add_mul, one_mul]
    omega

def scanBit (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (x : Reg (b+R)) (i : Fin J) : Bool :=
  (List.finRange (2^J)).any (fun j => hit pre (initialValue image x) j && j.val.testBit i.val)

def block (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J) :
    GrandDAGBlock (b+R) (Fin (b+J)) :=
  (loop (initial image) pre (List.finRange (2^J))).select
    (Fin.addCases GrandScanWire.image GrandScanWire.rank)

/-- Exact raw semantics, with no assumption that the source is legal. In
particular duplicate hits are ORed, and invalid raw preimages are masked only
by their flag in the equality test; they are not changed into zero data. -/
theorem value_block (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (x : Reg (b+R)) :
    (block image pre).value x = Fin.addCases (image.value x) (scanBit image pre x) := by
  funext i
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) i
  · simp [block, initialValue]
  · simp [block, value_loop_rank, initialValue, scanBit]

/-- The graph actually contains one image splice and all 2^J preimage
splices. Equality, two position constants per step, and every rank OR are
charged. No bound on classical source generation is inferred from this. -/
theorem nodes_block (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J) :
    (block image pre).nodes ≤ image.nodes+1+2^J*(pre.nodes+3*b+4+3*J) := by
  simpa [block] using nodes_loop (initial image) pre (List.finRange (2^J))

def outputValue (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (x : Reg (b+R)) (y : Reg (b+J)) : Reg (b+J) :=
  fun i => y i ^^ (Fin.addCases (image.value x) (scanBit image pre x) : Reg (b+J)) i

theorem output_block (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (x : Reg (b+R)) (y : Reg (b+J)) :
    booleanDAGOutput (block image pre).graph (block image pre).out x y =
      outputValue image pre x y := by
  unfold booleanDAGOutput outputValue
  exact congrArg (fun f i => y i ^^ f i) (value_block image pre x)

/-- Complete phase-one column of the new backend's actual positive finite
word, at arbitrary physical positions and arbitrary outside background. -/
theorem code_basis {L : ℕ} (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L)
    (background : Reg L) (x : Reg (b+R)) (y : Reg (b+J)) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (block image pre).graph (block image pre).out e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background
        (booleanDAGInput (b+R) (block image pre).nodes (b+J) x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background
        (booleanDAGInput (b+R) (block image pre).nodes (b+J) x
          (outputValue image pre x y))) := by
  simpa only [output_block] using grandBooleanCode_basis
    (block image pre).graph (block image pre).out e background x y

/-- The same word acts coherently on arbitrary joint input/output and outside
families. Scratch starts zero; no phase or selector failure is discarded. -/
theorem code_coherent {L : ℕ} (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L)
    (T : Type) [Fintype T] (background : T → Reg L)
    (amplitude : T → Reg (b+R) → Reg (b+J) → ℂ) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (block image pre).graph (block image pre).out e))
      (∑ t, ∑ x, ∑ y, amplitude t x y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
        (booleanDAGInput (b+R) (block image pre).nodes (b+J) x y))) =
      ∑ t, ∑ x, ∑ y, amplitude t x y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
        (booleanDAGInput (b+R) (block image pre).nodes (b+J) x (outputValue image pre x y))) := by
  simpa only [output_block] using grandBooleanCode_coherent_family
    (block image pre).graph (block image pre).out e T background amplitude

/-- Costs are derived from node construction and the separate syntactic
native-lowering count, never from equality of the executed matrices. -/
theorem code_resources {L : ℕ} (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L) :
    let code := grandBooleanCode (block image pre).graph (block image pre).out e
    finiteWordLegal L code = true ∧ QueryCount (finiteCodeCircuit L code) = 0 ∧
      GateCount (finiteCodeCircuit L code) = code.length ∧
      code.length ≤ 30*(image.nodes+1+2^J*(pre.nodes+3*b+4+3*J))+(b+J) := by
  have h := grandBooleanCode_resources (block image pre).graph (block image pre).out e
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (by have hn := nodes_block image pre; omega)⟩
end GrandDAGScan
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
