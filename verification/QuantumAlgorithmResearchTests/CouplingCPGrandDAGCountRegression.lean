import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountWord
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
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

/-! Source-connected count generation: real primitive programs, holes 3/1,
zero original seeds, padded seed garbage, clipped probabilities, full-width
products and the k+1 high quotient bit. No output/count certificate is supplied.
The large DAG is consumed by uniform theorems, not simulated as a matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandDAGCount
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCounts
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
private abbrev pre := Tests.CouplingCPGrandDAGScan.wordFixturePre
private noncomputable abbrev G := Tests.CouplingCPGrandDAGScan.wordFixtureGrand
private noncomputable abbrev P := Tests.CouplingCPGrandDAGScan.wordFixtureSlots

/-- Actual fields by encoded seed: (3,1),(0,1),(1,3),(3,0).
The last seed is padded and deliberately has invalid denominator garbage. -/
private def prob : GrandDAGBlock 2 (Fin 4) where
  nodes := 9
  graph := ((((((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg (0 : Fin 2))).snoc (.xor 0 1)).snoc
    (.neg 3)).snoc (.conj 0 1)).snoc (.neg 5)).snoc (.conj 2 1)).snoc
    (.xor 2 1)).snoc (.conj 2 1)).snoc (.xor 8 9)
  out := ![10,4,6,7]

/-- ratio(x++a) is 1/3 for a=0 and 3/2 for a=1. -/
private def ratio : GrandDAGBlock 2 (Fin 4) where
  nodes := 2
  graph := (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true)).snoc (.neg 1)
  out := ![2,1,3,2]

private abbrev g := array (B:=2) 3 pre prob ratio 3 (by decide)
private noncomputable abbrev D := fields (b:=1) (B:=2) 2 3 prob ratio

private theorem snoc_value {m n : ℕ} (d : BooleanDAG m n)
    (node : BooleanNode (m+n)) (v : Reg m) (i : Fin (m+(n+1))) :
    booleanDAGValue (d.snoc node) v i =
      if hi : i.val < m+n then booleanDAGValue d v ⟨i.val,hi⟩
      else booleanNodeValue node (booleanDAGValue d v) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [booleanDAGValue]

private theorem nil_value {m : ℕ} (v : Reg m) : booleanDAGValue (.nil : BooleanDAG m 0) v = v := rfl

private theorem decoded_probability (r : Fin 3) :
    (fields (b:=1) (B:=2) 2 3 prob ratio).probability r =
      if r=0 then (3,1) else if r=1 then (0,1) else (1,3) := by
  fin_cases r <;>
    simp [fields,decodePair,boolean_word_lsb_value,Fin.sum_univ_succ,prob,
      GrandDAGBlock.value,snoc_value,nil_value,booleanNodeValue,lo,hi,bits]
  all_goals decide

private theorem decoded_ratio (x a : Fin 2) :
    (fields (b:=1) (B:=2) 2 3 prob ratio).ratio x a =
      if a=0 then (1,3) else (3,2) := by
  fin_cases x <;> fin_cases a <;>
    simp [fields,decodePair,boolean_word_lsb_value,Fin.sum_univ_succ,ratio,
      GrandDAGBlock.value,snoc_value,nil_value,booleanNodeValue,lo,hi,bits,pair]

private theorem leaf (a : Fin 2) (r j : Fin 4) :
    booleanWordLSBValue 4 (fun i => g.value (bits 1 a.val) (index (R:=2) (J:=2) (k:=3) (r,j) i)) =
      sourceCount (b:=1) (B:=2) (J:=2) 3 prob ratio 3 G P a (r,j) := by
  unfold sourceCount
  exact value_array_count (b:=1) (B:=2) (R:=2) (J:=2) G P pre prob ratio Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw 3 (by decide) a (r,j)

/-- These jointly catch pclip, product truncation, omitted 2^k bit, invalid
raw masking, zero p, padded zero output and an illicit original-P mask. -/
example :
    booleanWordLSBValue 4 (fun i => g.value (bits 1 0) (index (R:=2) (J:=2) (k:=3) (0,3) i)) = 2 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 1) (index (R:=2) (J:=2) (k:=3) (0,1) i)) = 8 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 1) (index (R:=2) (J:=2) (k:=3) (2,1) i)) = 4 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 0) (index (R:=2) (J:=2) (k:=3) (2,3) i)) = 0 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 1) (index (R:=2) (J:=2) (k:=3) (1,1) i)) = 0 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 0) (index (R:=2) (J:=2) (k:=3) (0,0) i)) = 0 ∧
    booleanWordLSBValue 4 (fun i => g.value (bits 1 1) (index (R:=2) (J:=2) (k:=3) (3,1) i)) = 0 := by
  refine ⟨(leaf 0 0 3).trans ?_,(leaf 1 0 1).trans ?_,(leaf 1 2 1).trans ?_,
    (leaf 0 2 3).trans ?_,(leaf 1 1 1).trans ?_,(leaf 0 0 0).trans ?_,(leaf 1 3 1).trans ?_⟩
  all_goals
    simp only [sourceCount,GrandNumericalFields.slotCount,GrandNumericalFields.weightPair,
      decoded_probability,decoded_ratio]
    decide

/-- The highest count bit is a real output selector, not modulo 2^k. -/
example : g.value (bits 1 1) (index (R:=2) (J:=2) (k:=3) (0,1) (3 : Fin 4)) = true := by
  have h := congrFun (value_array_bits (B:=2) 3 pre prob ratio 3 (by decide) G P
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw 1 (0,1)) 3
  exact h.trans (by decide)

/-- The padded leaf is actually the two-constant branch; no primitive is
spliced there. Its zero value alone would not establish this fact. -/
example : (slot (B:=2) 3 pre prob ratio 3 (by decide) (3 : Fin 4) (1 : Fin 4)).nodes = 2 := by
  rw [nodes_slot]
  decide

example : index (R:=2) (J:=2) (k:=3) ((2 : Fin 4),(1 : Fin 4)) (3 : Fin 4) = 39 := by decide

/-- A literal original-count source consumer, arbitrary output target and
external wires; the original seed capacity is also available, not inferred. -/
example {L : ℕ} (e : Fin (1+g.nodes+64) ↪ Fin L) (bg : Reg L)
    (a : Fin 2) (y : Reg 64) :
    ApplyGate (finiteCodeWordMatrix L (code (B:=2) 3 pre prob ratio 3 (by decide) e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput 1 g.nodes 64 (bits 1 a.val) y))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput 1 g.nodes 64 (bits 1 a.val)
        (fun i => y i ^^ booleanWordEncode 4
          (if hr : (address (R:=2) (J:=2) (k:=3) i).1.1.val < 3 then
            GrandNumericalFields.slotCount G P D 8 a (⟨(address (R:=2) (J:=2) (k:=3) i).1.1.val,hr⟩,(address (R:=2) (J:=2) (k:=3) i).1.2)
           else 0) (address (R:=2) (J:=2) (k:=3) i).2))) :=
  basis_source (B:=2) 3 pre prob ratio 3 (by decide) G P
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw e bg a y

example (a : Fin 2) (r : Fin 3) (j : Fin 4) :
    booleanWordLSBValue 4 (fun i => g.value (bits 1 a.val)
      (index (R:=2) (J:=2) (k:=3) (⟨r.val,lt_of_lt_of_le r.isLt (by decide : 3 ≤ 2^2)⟩,j) i)) =
      GrandNumericalFields.slotCount G P D 8 a (r,j) :=
  value_array_source (B:=2) G P pre prob ratio Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw (by decide) 3 (by decide) a r j

example {L : ℕ} (e : Fin (1+g.nodes+64) ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (amp : T → ℂ)
    (a : T → Fin 2) (y : T → Reg 64) :
    ApplyGate (finiteCodeWordMatrix L (code (B:=2) 3 pre prob ratio 3 (by decide) e))
      (∑ t, amp t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput 1 g.nodes 64 (bits 1 (a t).val) (y t)))) =
      ∑ t, amp t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t)
        (booleanDAGInput 1 g.nodes 64 (bits 1 (a t).val)
          (sourceOutput (b:=1) (B:=2) (J:=2) 3 prob ratio 3 G P (a t) (y t)))) :=
  coherent_source (B:=2) 3 pre prob ratio 3 (by decide) G P
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_flag
    Tests.CouplingCPGrandDAGScan.wordFixtureMatches.pre_raw e T bg amp a y

example {L : ℕ} (e : Fin (1+g.nodes+64) ↪ Fin L) :
    finiteWordLegal L (code (B:=2) 3 pre prob ratio 3 (by decide) e) = true ∧
      QueryCount (finiteCodeCircuit L (code (B:=2) 3 pre prob ratio 3 (by decide) e)) = 0 ∧
      GateCount (finiteCodeCircuit L (code (B:=2) 3 pre prob ratio 3 (by decide) e)) =
        (code (B:=2) 3 pre prob ratio 3 (by decide) e).length ∧
      (code (B:=2) 3 pre prob ratio 3 (by decide) e).length ≤ 30*g.nodes+64 :=
  resources (B:=2) 3 pre prob ratio 3 (by decide) e

example : g.nodes ≤ 1+16*(9+3+2+22*2^2+63*2+20*7^2+6*7+3+15) :=
  nodes_array_le (B:=2) 3 pre prob ratio 3 (by decide)

/-- k=0 still has one quotient output bit; a zero denominator returns zero
under the new backend's explicit Nat semantics. -/
example :
    booleanWordLSBValue 1 (fun i =>
      (count (GrandDAGBlock.input 2) 0 (by decide : 0<1)
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))).value (fun _ => true) (.inr i)) = 1 ∧
    booleanWordLSBValue 1 (fun i =>
      (count (GrandDAGBlock.input 2) 0 (by decide : 0<1)
        (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2))).value (fun i => decide (i=0)) (.inr i)) = 0 := by
  constructor
  all_goals rw [value_count_nat]; decide
/-- Zero-bit seed and rank banks, with the sole encoded seed genuinely valid. -/
private noncomputable def oneGrand : GrandRepresentation Tests.CouplingCPGrandDAGScan.wordFixtureSource 1 where
  probability := fun _ => 1
  nonneg := by intros; norm_num
  normalized := by simp
  image := fun _ x => x
  coupling_eq := by intros; rw [Tests.CouplingCPGrandDAGScan.wordFixtureCoupling]; simp [eq_comm]

private noncomputable def oneSlots : GrandSlots oneGrand 1 where
  lookup := fun a _ _ => some a
  sound := by intro a r j x h; exact (Option.some.inj h).symm
  complete := by intro r x; exact ⟨0,rfl,fun j _ => Subsingleton.elim j 0⟩

private def onePre : Preimage 1 0 0 := ⟨1,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true),![1,0]⟩
private def oneProb : GrandDAGBlock 0 (Fin 2) := ⟨1,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true),![0,0]⟩
private def oneRatio : GrandDAGBlock 2 (Fin 2) := ⟨1,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true),![2,2]⟩
private theorem oneFlag (a : Fin 2) (r j : Fin 1) :
    onePre.value (sourcePreInput (b:=1) (R:=0) (J:=0) a r j) 0 = (oneSlots.lookup a r j).isSome := rfl
private theorem oneRaw (a : Fin 2) (r j : Fin 1) (x : Fin 2)
    (h : oneSlots.lookup a r j = some x) (i : Fin 1) :
    onePre.value (sourcePreInput (b:=1) (R:=0) (J:=0) a r j) i.succ = bits 1 x.val i := by
  have hx : a=x := Option.some.inj h
  subst x
  fin_cases i
  rfl

example : booleanWordLSBValue 1 (fun i =>
    (array (B:=1) 1 onePre oneProb oneRatio 0 (by decide)).value (bits 1 0) (index (R:=0) (J:=0) (k:=0) (0,0) i)) = 1 := by
  exact (value_array_count (B:=1) oneGrand oneSlots onePre oneProb oneRatio oneFlag oneRaw 0 (by decide) 0 (0,0)).trans (by decide)

example : booleanWordLSBValue 4 (fun i =>
    (array (B:=1) 1 onePre oneProb oneRatio 3 (by decide)).value (bits 1 1) (index (R:=0) (J:=0) (k:=3) (0,0) i)) = 8 := by
  exact (value_array_count (B:=1) oneGrand oneSlots onePre oneProb oneRatio oneFlag oneRaw 3 (by decide) 1 (0,0)).trans (by decide)
end Tests.CouplingCPGrandDAGCount
