import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountArray
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncodingData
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
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual fixed-word execution of the primitive-source count array. The
same constructed graph supplies the return values, phase-one XOR action,
coherent external-reference action and gate bill. This is a clean count XOR
word, not yet a contiguous load/TREE/unload implementation. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace GrandDAGCounts
variable {b B R J k L : ℕ}

private theorem uint_injective (w : ℕ) : Function.Injective (booleanWordLSBValue w) := by
  intro a b h
  have hf : bitVecEquiv w (fun j => a (Fin.rev j)) = bitVecEquiv w (fun j => b (Fin.rev j)) := Fin.ext h
  have he := (bitVecEquiv w).injective hf
  funext i
  simpa only [Fin.rev_rev] using congrFun he (Fin.rev i)

private theorem encode_value (w v : ℕ) :
    booleanWordLSBValue w (booleanWordEncode w v) = v % 2^w := by
  simp [booleanWordLSBValue,booleanWordEncode]

variable (κ : ℕ) (pre : GrandDAGScan.Preimage b R J)
variable (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
variable (k : ℕ) (hB : 0 < B)

abbrev Wires := Fin (b+(array κ pre prob ratio k hB).nodes+OutputWidth R J k)

def code (e : Wires κ pre prob ratio k hB ↪ Fin L) : List FiniteGateCode :=
  grandBooleanCode (array κ pre prob ratio k hB).graph (array κ pre prob ratio k hB).out e

def output (x : Reg b) (y : Reg (OutputWidth R J k)) : Reg (OutputWidth R J k) :=
  fun i => y i ^^ (array κ pre prob ratio k hB).value x i

/-- Every raw input column, arbitrary XOR target and arbitrary outside bits.
All counted DAG workspace starts and ends zero; the phase is exactly one. -/
theorem basis_raw (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (bg : Reg L) (x : Reg b) (y : Reg (OutputWidth R J k)) :
    ApplyGate (finiteCodeWordMatrix L (code κ pre prob ratio k hB e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k) x y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k) x
          (output κ pre prob ratio k hB x y))) :=
  grandBooleanCode_basis _ _ e bg x y

/-- Full coherent raw action, including arbitrary entanglement with outside
wires. The exact same positive fixed-gate word is used in every summand. -/
theorem coherent_raw (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L)
    (amplitude : T → Reg b → Reg (OutputWidth R J k) → ℂ) :
    ApplyGate (finiteCodeWordMatrix L (code κ pre prob ratio k hB e))
      (∑ t, ∑ x, ∑ y, amplitude t x y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k) x y))) =
      ∑ t, ∑ x, ∑ y, amplitude t x y • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k) x
          (output κ pre prob ratio k hB x y))) :=
  grandBooleanCode_coherent_family _ _ e T bg amplitude

variable {n : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))

def sourceCount (a : Fin n) (p : Position R J) : ℕ :=
  if hr : p.1.val < κ then
    GrandNumericalFields.slotCount G P (fields n κ prob ratio) (2^k) a (⟨p.1.val,hr⟩,p.2)
  else 0

def sourceOutput (a : Fin n) (y : Reg (OutputWidth R J k)) : Reg (OutputWidth R J k) :=
  fun i => y i ^^ booleanWordEncode (k+1) (sourceCount κ prob ratio k G P a (address i).1) (address i).2

variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 =
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = GrandDAGScan.bits b x.val i)

include hflag hraw

/-- The actual output bits encode counts from the original source and the
actual decoded numeric programs, without an input count/accuracy certificate. -/
theorem value_array_bits (a : Fin n) (p : Position R J) :
    (fun i => (array κ pre prob ratio k hB).value (GrandDAGScan.bits b a.val) (index p i)) =
      booleanWordEncode (k+1) (sourceCount κ prob ratio k G P a p) := by
  have hv := value_array_count G P pre prob ratio hflag hraw k hB a p
  change booleanWordLSBValue (k+1) _ = sourceCount κ prob ratio k G P a p at hv
  have hb : sourceCount κ prob ratio k G P a p < 2^(k+1) := by
    rw [← hv]
    exact (bitVecEquiv (k+1) (fun j =>
      (array κ pre prob ratio k hB).value (GrandDAGScan.bits b a.val) (index p (Fin.rev j)))).isLt
  apply uint_injective (k+1)
  rw [encode_value,Nat.mod_eq_of_lt hb]
  exact hv

private theorem output_source (a : Fin n) (y : Reg (OutputWidth R J k)) :
    output κ pre prob ratio k hB (GrandDAGScan.bits b a.val) y =
      sourceOutput κ prob ratio k G P a y := by
  funext i
  have hv := congrFun (value_array_bits κ pre prob ratio k hB G P hflag hraw a (address i).1) (address i).2
  rw [index_address] at hv
  exact congrArg (fun z => y i ^^ z) hv

/-- The same emitted word XORs the ORIGINAL source counts. Seed padding,
zero numerical fields and malformed invalid raw values follow value_slot. -/
theorem basis_source (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (bg : Reg L) (a : Fin n) (y : Reg (OutputWidth R J k)) :
    ApplyGate (finiteCodeWordMatrix L (code κ pre prob ratio k hB e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k)
          (GrandDAGScan.bits b a.val) y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k)
          (GrandDAGScan.bits b a.val) (sourceOutput κ prob ratio k G P a y))) := by
  rw [← output_source κ pre prob ratio k hB G P hflag hraw a y]
  exact basis_raw κ pre prob ratio k hB e bg _ y

/-- Complex coherent source families, retaining the external background and
arbitrary initial count targets. No measurement or successful corner is used. -/
theorem coherent_source (e : Wires κ pre prob ratio k hB ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (amplitude : T → ℂ)
    (a : T → Fin n) (y : T → Reg (OutputWidth R J k)) :
    ApplyGate (finiteCodeWordMatrix L (code κ pre prob ratio k hB e))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k)
          (GrandDAGScan.bits b (a t).val) (y t)))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput b (array κ pre prob ratio k hB).nodes (OutputWidth R J k)
          (GrandDAGScan.bits b (a t).val) (sourceOutput κ prob ratio k G P (a t) (y t)))) := by
  classical
  simp only [ApplyGate,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v)
    (basis_source κ pre prob ratio k hB G P hflag hraw e (bg t) (a t) (y t))

omit G P hflag hraw in
/-- Actual fixed-gate bill and workspace of the same fully generated array.
The width is b + actual nodes + all encoded (k+1)-bit count outputs. -/
theorem resources (e : Wires κ pre prob ratio k hB ↪ Fin L) :
    finiteWordLegal L (code κ pre prob ratio k hB e) = true ∧
      QueryCount (finiteCodeCircuit L (code κ pre prob ratio k hB e)) = 0 ∧
      GateCount (finiteCodeCircuit L (code κ pre prob ratio k hB e)) = (code κ pre prob ratio k hB e).length ∧
      (code κ pre prob ratio k hB e).length ≤ 30*(array κ pre prob ratio k hB).nodes+OutputWidth R J k :=
  grandBooleanCode_resources _ _ e

omit G P hflag hraw in
theorem unitary (e : Wires κ pre prob ratio k hB ↪ Fin L) :
    finiteCodeWordMatrix L (code κ pre prob ratio k hB e) ∈ Matrix.unitaryGroup (Reg L) ℂ :=
  (finite_code_word_determinant_invariant L _ (resources κ pre prob ratio k hB e).1).1
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
