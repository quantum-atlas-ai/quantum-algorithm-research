import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGSourceCleanup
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

/-! Strict consumers of the new append-only source backend: holes, ranks in
nonincreasing order, two zero-probability seeds, a padded seed code and invalid
raw garbage. These are actual DAG/gate consumers, not Python CSE identities. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators

private noncomputable def identitySource : CouplingSource (Fin 2) where
  kernel := fun a x => if a=x then 1 else 0
  coupling := fun a b x y => if a=x ∧ b=y then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; simp [eq_comm]
  marginal_left := by intro a x y; by_cases h : a=x <;> simp [h, eq_comm]
  marginal_right := by intro b x y; by_cases h : b=y <;> simp [h, eq_comm]
  absorbing := by intro a b x; fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num
  symmetric := by intros; simp [and_comm]

private noncomputable def grand : GrandRepresentation identitySource 3 where
  probability := fun r => if r=0 then 1 else 0
  nonneg := by intro r; split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := fun _ x => x
  coupling_eq := by intros; simp [identitySource, eq_comm]

private def rankAt (x : Fin 2) : Fin 4 := if x=0 then 3 else 1

private noncomputable def slots : GrandSlots grand 4 where
  lookup := fun a _ j => if j=rankAt a then some a else none
  sound := by
    intro a r j x hj
    change x=a
    split_ifs at hj with h
    · exact (Option.some.inj hj).symm
  complete := by
    intro r x
    change ∃! j : Fin 4, (if j=rankAt x then some x else none)=some x
    refine ⟨rankAt x, by simp, ?_⟩
    intro j hj
    by_cases h : j=rankAt x
    · exact h
    · simp [h] at hj

private def image : GrandDAGBlock 3 (Fin 1) := ⟨0, .nil, fun _ => 0⟩

private def pre : Preimage 1 2 2 where
  nodes := 3
  graph := ((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.xor (0 : Fin 5) 4)).snoc (.conj 3 5)).snoc (.neg 4)
  out := ![6,7]

private theorem snoc_value {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (x : Reg m) (i : Fin (m+(n+1))) :
    booleanDAGValue (g.snoc node) x i =
      if hi : i.val < m+n then booleanDAGValue g x ⟨i.val,hi⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [booleanDAGValue]

private theorem nil_value {m : ℕ} (v : Reg m) : booleanDAGValue (.nil : BooleanDAG m 0) v = v := rfl

private theorem pre_value (v : Reg 5) :
    pre.value v 0 = (v 3 && (v 0 ^^ v 4)) ∧ pre.value v 1 = !(v 4) := by
  constructor <;> simp [pre, GrandDAGBlock.value, snoc_value, nil_value, booleanNodeValue]

private theorem sourceMatches : Matches grand slots image pre where
  state_capacity := by decide
  seed_capacity := by decide
  image_value := by intro r x i; fin_cases i; rfl
  pre_flag := by
    intro a r j
    rw [(pre_value _).1]
    fin_cases a <;> fin_cases r <;> fin_cases j <;> decide
  pre_raw := by
    intro a r j x hj i
    fin_cases i
    change pre.value (sourcePreInput a r j) 1 = bits 1 x.val 0
    rw [(pre_value _).2]
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;>
      simp_all [slots, rankAt] <;> decide

example : grand.probability 1 = 0 ∧ grand.probability 2 = 0 := by
  constructor
  · change (if (1 : Fin 3)=0 then (1 : ℝ) else 0) = 0
    exact ite_eq_right (by decide)
  · change (if (2 : Fin 3)=0 then (1 : ℝ) else 0) = 0
    exact ite_eq_right (by decide)

/-- Rank 3 for state 0, rank 1 for state 1, not a sorted or packed list. -/
example (r : Fin 3) : scanBit image pre (stateSeed (b:=1) (R:=2) (0 : Fin 2) r) 0 = true ∧
    scanBit image pre (stateSeed (b:=1) (R:=2) (0 : Fin 2) r) 1 = true ∧
    scanBit image pre (stateSeed (b:=1) (R:=2) (1 : Fin 2) r) 0 = true ∧
    scanBit image pre (stateSeed (b:=1) (R:=2) (1 : Fin 2) r) 1 = false := by
  constructor
  · exact scanBit_of_lookup (b:=1) (R:=2) (J:=2) grand slots image pre sourceMatches 0 r 3 0 (by simp [slots, rankAt]) 0
  constructor
  · exact scanBit_of_lookup (b:=1) (R:=2) (J:=2) grand slots image pre sourceMatches 0 r 3 0 (by simp [slots, rankAt]) 1
  constructor
  · exact scanBit_of_lookup (b:=1) (R:=2) (J:=2) grand slots image pre sourceMatches 1 r 1 1 (by simp [slots, rankAt]) 0
  · exact scanBit_of_lookup (b:=1) (R:=2) (J:=2) grand slots image pre sourceMatches 1 r 1 1 (by simp [slots, rankAt]) 1

/-- The invalid output is 1 at a=0,j=0. The code uses its false validity
flag, rather than replacing the raw value or assuming it is zero. -/
example : pre.value (sourcePreInput (b:=1) (R:=2) (J:=2) (0 : Fin 2) (0 : Fin 3) 0) 0 = false ∧
    pre.value (sourcePreInput (b:=1) (R:=2) (J:=2) (0 : Fin 2) (0 : Fin 3) 0) 1 = true := by
  rw [(pre_value _).1, (pre_value _).2]
  decide

private def scanner : GrandDAGBlock 3 (Fin 3) := block (b:=1) (R:=2) (J:=2) image pre

example {L : ℕ} (e : Fin (3+scanner.nodes+3) ↪ Fin L)
    (bg : Reg L) (a : Fin 2) (r : Fin 3) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (m:=3) (n:=scanner.nodes) (o:=3) scanner.graph scanner.out e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput 3 scanner.nodes 3
        (stateSeed (b:=1) (R:=2) a r) (oldRank (b:=1) (J:=2) a (rankAt a))))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e bg (booleanDAGInput 3 scanner.nodes 3
        (stateSeed (b:=1) (R:=2) a r) (fun _ => false))) :=
  source_code_cleanup (b:=1) (R:=2) (J:=2) grand slots image pre sourceMatches e bg a r (rankAt a) a (by simp [slots])

example {L : ℕ} (e : Fin (3+scanner.nodes+3) ↪ Fin L) :
    let word := grandBooleanCode (m:=3) (n:=scanner.nodes) (o:=3) scanner.graph scanner.out e
    finiteWordLegal L word = true ∧ QueryCount (finiteCodeCircuit L word) = 0 ∧
      GateCount (finiteCodeCircuit L word) = word.length ∧ word.length ≤ 1953 := by
  simpa only [scanner,image,pre,Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] using
    code_resources (b:=1) (R:=2) (J:=2) image pre e

example : scanner.nodes = 53 := by decide

/-- This is raw padded seed code 3, outside Fin 3. The unconditional actual
scanner specification still computes the same rank for this particular DAG. -/
private theorem padded_rank (x : Fin 2) (i : Fin 2) :
    scanBit image pre (stateSeed (b:=1) (R:=2) x (3 : Fin 4)) i = (rankAt x).val.testBit i.val := by
  fin_cases x <;> fin_cases i <;> decide

example (x : Fin 2) : outputValue image pre (stateSeed (b:=1) (R:=2) x (3 : Fin 4))
    (oldRank (b:=1) (J:=2) x (rankAt x)) = (fun _ => false) := by
  funext i
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) i
  · fin_cases bit
    change (bits 1 x.val 0 ^^ bits 1 x.val 0) = false
    simp
  · simp [outputValue, oldRank, padded_rank, bits]

/-- J=0 and R=0 still visit their single position and have a real emitted
image/flag/equality computation. No scan is silently dropped. -/
private def emptyImage : GrandDAGBlock 1 (Fin 1) := ⟨0, .nil, id⟩
private def emptyPre : Preimage 1 0 0 := ⟨1, (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil).snoc (.constant true), ![1,0]⟩

example : (block emptyImage emptyPre).nodes = 9 := by decide
example (v : Reg 1) : (block emptyImage emptyPre).value v 0 = v 0 := by
  rw [value_block]
  rfl

/-- General coherent type is consumed explicitly, not inferred from a
finite truth-table test of the fixture. -/
example {N κ' b' R' J' L : ℕ} {S : CouplingSource (Fin N)}
    (G : GrandRepresentation S κ') (P : GrandSlots G (2^J'))
    (im : GrandDAGBlock (b'+R') (Fin b')) (pr : Preimage b' R' J')
    (hm : Matches G P im pr) (e : Fin (b'+R'+(block im pr).nodes+(b'+J')) ↪ Fin L)
    (T : Type) [Fintype T] (bg : T → Reg L) (amp : T → ℂ)
    (a : T → Fin N) (r : T → Fin κ') (j : T → Fin (2^J')) (x : T → Fin N)
    (hj : ∀ t, P.lookup (a t) (r t) (j t) = some (x t)) :
    ApplyGate (finiteCodeWordMatrix L (grandBooleanCode (block im pr).graph (block im pr).out e))
      (∑ t, amp t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t) (booleanDAGInput (b'+R')
        (block im pr).nodes (b'+J') (stateSeed (b:=b') (R:=R') (x t) (r t)) (oldRank (b:=b') (J:=J') (a t) (j t))))) =
      ∑ t, amp t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (bg t) (booleanDAGInput (b'+R')
        (block im pr).nodes (b'+J') (stateSeed (b:=b') (R:=R') (x t) (r t)) (fun _ => false))) :=
  source_code_cleanup_coherent G P im pr hm e T bg amp a r j x hj
/-! Shared data for further strict actual-word/frame consumers. The existing
fixture proofs remain unchanged; these aliases expose no quantum certificate. -/
noncomputable def wordFixtureSource : CouplingSource (Fin 2) := identitySource
noncomputable def wordFixtureGrand : GrandRepresentation wordFixtureSource 3 := grand
noncomputable def wordFixtureSlots : GrandSlots wordFixtureGrand 4 := slots
def wordFixtureImage : GrandDAGBlock 3 (Fin 1) := image
def wordFixturePre : Preimage 1 2 2 := pre
def wordFixtureRank (x : Fin 2) : Fin 4 := rankAt x
theorem wordFixtureMatches : Matches wordFixtureGrand wordFixtureSlots wordFixtureImage wordFixturePre := sourceMatches

theorem wordFixtureCoupling (a b x y : Fin 2) :
    wordFixtureSource.coupling a b x y = if a=x ∧ b=y then 1 else 0 := rfl

end Tests.CouplingCPGrandDAGScan
