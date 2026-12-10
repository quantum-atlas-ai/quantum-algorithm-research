import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGNodes
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath

/-!
# Computable finite Toffoli, Fredkin, and Boolean-DAG words

Frozen auxiliary contract `SW-FINITE-BOOLEAN-WORDS`:

* `finiteToffoliWord a b t` is an explicit list of fifteen fixed tags. On three
  distinct valid wires its actual `finiteCodeCircuit` equals the already proved
  `reflectionCompile (toffoliLocalSteps a b t)` exactly.
* `finiteFredkinWord c a b` is CNOT(a,b), that Toffoli(c,b,a), CNOT(a,b): seventeen
  actual tags, with the exact controlled-swap action on every basis state.
* `finiteBooleanNodeWord` serializes the four constructors directly. An AND with
  repeated controls uses one CX, never an illegal repeated-control Toffoli.
* `finiteBooleanDAGComputeWord` recursively appends the predecessor word and the
  new node word. It is computable and has exact interpretation as the existing
  `booleanDAGComputeInto`, legality, and a flattened gate bound of `15*n`.

There is no arbitrary matrix in the returned syntax, no `Classical.choose`
word selection, and no new proof of the bottom-level Toffoli identity. The
interpreter is the existing rejecting finite-description interpreter. The
prefix-append implementation proves word length and semantics, NOT linear host
bit-time: a naive linked-list append implementation may copy prefixes repeatedly.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix

/-- The actual fixed fifteen-tag table, in head-first execution order. -/
def finiteToffoliWord (a b t : ℕ) : List FiniteGateCode :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t,
   .cx b t, .tdg t, .cx a t, .t b, .t t,
   .h t, .cx a b, .t a, .tdg b, .cx a b]

@[simp] theorem finiteToffoliWord_length (a b t : ℕ) :
    (finiteToffoliWord a b t).length = 15 := rfl

private theorem val_ne_of_fin_ne {N : ℕ} {a b : Fin N} (h : a ≠ b) : a.val ≠ b.val :=
  fun he => h (Fin.ext he)

/-- The computable table passes the actual rejecting interpreter's validation. -/
theorem finiteToffoliWord_legal {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteWordLegal N (finiteToffoliWord a.val b.val t.val) = true := by
  simp [finiteWordLegal, finiteToffoliWord, finiteCodeLegal, a.isLt, b.isLt, t.isLt,
    val_ne_of_fin_ne hab, val_ne_of_fin_ne hat, val_ne_of_fin_ne hbt]

/-- No new Toffoli proof is hidden here: the interpreted finite tags are exactly
those of the existing fifteen-gate theorem. -/
theorem finiteToffoliWord_circuit {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    finiteCodeCircuit N (finiteToffoliWord a.val b.val t.val) =
      reflectionCompile (toffoliLocalSteps a b t) := by
  simp [finiteCodeCircuit, finiteToffoliWord, finiteCodeMatrix, reflectionCompile,
    toffoliLocalSteps, reflectionGateMatrix, a.isLt, b.isLt, t.isLt,
    val_ne_of_fin_ne hab, val_ne_of_fin_ne hat, val_ne_of_fin_ne hbt]

/-- The real finite table consumes the established exact Toffoli semantics. -/
theorem finiteToffoliWord_basis {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (finiteCodeCircuit N (finiteToffoliWord a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b))) := by
  rw [finiteToffoliWord_circuit a b t hab hat hbt]
  exact (local_toffoli_fifteen_exact N a b t hab hat hbt).2.2 x

/-- A controlled swap is a paid seventeen-tag word, not a new primitive gate. -/
def finiteFredkinWord (c a b : ℕ) : List FiniteGateCode :=
  [.cx a b] ++ finiteToffoliWord c b a ++ [.cx a b]

@[simp] theorem finiteFredkinWord_length (c a b : ℕ) :
    (finiteFredkinWord c a b).length = 17 := by
  simp [finiteFredkinWord]

/-- The literal controlled-swap permutation, with no clean-bit assumptions. -/
def finiteFredkinBasis {N : ℕ} (c a b : Fin N) (x : Reg N) : Reg N :=
  if x c then Function.update (Function.update x a (x b)) b (x a) else x

theorem finiteFredkinWord_legal {N : ℕ} (c a b : Fin N)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    finiteWordLegal N (finiteFredkinWord c.val a.val b.val) = true := by
  have ht := finiteToffoliWord_legal c b a hcb hca hab.symm
  simp only [finiteFredkinWord, finiteWordLegal, List.all_append, Bool.and_eq_true]
  exact ⟨⟨by simp [finiteCodeLegal, a.isLt, b.isLt, val_ne_of_fin_ne hab], ht⟩,
    by simp [finiteCodeLegal, a.isLt, b.isLt, val_ne_of_fin_ne hab]⟩

/-- Exact basis semantics of all seventeen interpreted tags. -/
theorem finiteFredkinWord_basis {N : ℕ} (c a b : Fin N)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (x : Reg N) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (finiteCodeCircuit N (finiteFredkinWord c.val a.val b.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (finiteFredkinBasis c a b x) := by
  have hprogram : finiteCodeCircuit N (finiteFredkinWord c.val a.val b.val) =
      [Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (cnotGate N a b)] ++
        finiteCodeCircuit N (finiteToffoliWord c.val b.val a.val) ++
          [Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (cnotGate N a b)] := by
    simp [finiteFredkinWord, finiteCodeCircuit, finiteCodeMatrix,
      a.isLt, b.isLt, val_ne_of_fin_ne hab]
  rw [hprogram, run_append, run_append]
  simp only [run_gate, run_nil]
  rw [applyGate_cnotGate_ket N a b hab,
    finiteToffoliWord_basis c b a hcb hca hab.symm,
    applyGate_cnotGate_ket N a b hab]
  congr 1
  funext w
  by_cases hwa : w = a
  · subst w
    cases hc : x c <;> cases ha : x a <;> cases hb : x b <;>
      simp [finiteFredkinBasis, Function.update_of_ne, hcb, hab, hab.symm, hc, ha, hb]
  · by_cases hwb : w = b
    · subst w
      cases hc : x c <;> cases ha : x a <;> cases hb : x b <;>
        simp [finiteFredkinBasis, Function.update_of_ne, hcb, hab, hab.symm, hc, ha, hb]
    · cases hc : x c <;>
        simp [finiteFredkinBasis, Function.update_of_ne, hwa, hwb, hc]

/-- Direct fixed-tag serializer for one Boolean constructor, targeting the next
wire. The serializer itself is independent of the ambient register size. -/
def finiteBooleanNodeWord {n : ℕ} : BooleanNode n → List FiniteGateCode
  | .constant false => []
  | .constant true => [.x n]
  | .neg a => [.cx a.val n, .x n]
  | .xor a b => [.cx a.val n, .cx b.val n]
  | .conj a b => if a = b then [.cx a.val n] else finiteToffoliWord a.val b.val n

private theorem source_ne_target {n L : ℕ} (h : n < L) (a : Fin n) :
    Fin.castLE h.le a ≠ (⟨n,h⟩ : Fin L) := by
  intro he
  have hv := congrArg Fin.val he
  exact (Nat.ne_of_lt a.isLt) hv

private theorem sources_ne {n L : ℕ} (h : n < L) (a b : Fin n) (hab : a ≠ b) :
    Fin.castLE h.le a ≠ Fin.castLE h.le b := by
  intro he
  apply hab
  apply Fin.ext
  simpa only [Fin.val_castLE] using congrArg (fun j : Fin L => j.val) he

/-- Every generated Boolean node word is legal in every sufficiently large
ambient register. -/
theorem finiteBooleanNodeWord_legal {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    finiteWordLegal L (finiteBooleanNodeWord node) = true := by
  cases node with
  | constant b => cases b <;> simp [finiteBooleanNodeWord, finiteWordLegal, finiteCodeLegal, h]
  | neg a =>
    simp [finiteBooleanNodeWord, finiteWordLegal, finiteCodeLegal, h,
      Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt]
  | xor a b =>
    simp [finiteBooleanNodeWord, finiteWordLegal, finiteCodeLegal, h,
      Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt,
      Nat.lt_trans b.isLt h, Nat.ne_of_lt b.isLt]
  | conj a b =>
    by_cases hab : a = b
    · subst b
      simp [finiteBooleanNodeWord, finiteWordLegal, finiteCodeLegal, h,
        Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt]
    · simpa only [finiteBooleanNodeWord, if_neg hab, Fin.val_castLE] using
        finiteToffoliWord_legal (Fin.castLE h.le a) (Fin.castLE h.le b) (⟨n,h⟩ : Fin L)
          (sources_ne h a b hab) (source_ne_target h a) (source_ne_target h b)

/-- Constructor serialization is exactly the established node gate list. -/
theorem finiteBooleanNodeWord_circuit {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    finiteCodeCircuit L (finiteBooleanNodeWord node) =
      reflectionCompile (booleanNodeSteps node h) := by
  cases node with
  | constant b =>
    cases b <;> simp [finiteBooleanNodeWord, booleanNodeSteps, finiteCodeCircuit,
      reflectionCompile, reflectionGateMatrix, finiteCodeMatrix, h]
  | neg a =>
    simp [finiteBooleanNodeWord, booleanNodeSteps, finiteCodeCircuit,
      reflectionCompile, reflectionGateMatrix, finiteCodeMatrix, Fin.castLE, h,
      Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt]
  | xor a b =>
    simp [finiteBooleanNodeWord, booleanNodeSteps, finiteCodeCircuit,
      reflectionCompile, reflectionGateMatrix, finiteCodeMatrix, Fin.castLE, h,
      Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt,
      Nat.lt_trans b.isLt h, Nat.ne_of_lt b.isLt]
  | conj a b =>
    by_cases hab : a = b
    · subst b
      simp [finiteBooleanNodeWord, booleanNodeSteps, finiteCodeCircuit,
        reflectionCompile, reflectionGateMatrix, finiteCodeMatrix, Fin.castLE, h,
        Nat.lt_trans a.isLt h, Nat.ne_of_lt a.isLt]
    · simpa only [finiteBooleanNodeWord, booleanNodeSteps, if_neg hab, Fin.val_castLE] using
        finiteToffoliWord_circuit (Fin.castLE h.le a) (Fin.castLE h.le b) (⟨n,h⟩ : Fin L)
          (sources_ne h a b hab) (source_ne_target h a) (source_ne_target h b)

/-- Exact flattened length agrees with the source node list. -/
theorem finiteBooleanNodeWord_length_eq {n L : ℕ} (node : BooleanNode n) (h : n < L) :
    (finiteBooleanNodeWord node).length = (booleanNodeSteps node h).length := by
  cases node with
  | constant b => cases b <;> rfl
  | neg a => rfl
  | xor a b => rfl
  | conj a b =>
    by_cases hab : a = b <;>
      simp [finiteBooleanNodeWord, booleanNodeSteps, hab, toffoliLocalSteps_length]

theorem finiteBooleanNodeWord_length_le {n : ℕ} (node : BooleanNode n) :
    (finiteBooleanNodeWord node).length ≤ 15 := by
  cases node with
  | constant b => cases b <;> simp [finiteBooleanNodeWord]
  | neg a => simp [finiteBooleanNodeWord]
  | xor a b => simp [finiteBooleanNodeWord]
  | conj a b => by_cases hab : a = b <;> simp [finiteBooleanNodeWord, hab]

/-- The serializer preserves the full arbitrary-target Boolean-node action. -/
theorem finiteBooleanNodeWord_basis {n L : ℕ} (node : BooleanNode n) (h : n < L)
    (x : Reg L) :
    Run (1 : Matrix (Reg L) (Reg L) ℂ)
      (finiteCodeCircuit L (finiteBooleanNodeWord node)) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x (⟨n,h⟩ : Fin L)
        (x ⟨n,h⟩ ^^ booleanNodeValue node (fun i => x (Fin.castLE h.le i)))) := by
  rw [finiteBooleanNodeWord_circuit node h]
  exact boolean_node_basis node h x

/-- Computable topological serializer. Each node contributes its actual fixed
word; no classical choice of an existential synthesis result is performed. -/
def finiteBooleanDAGComputeWord {m : ℕ} : {n : ℕ} → BooleanDAG m n → List FiniteGateCode
  | _, .nil => []
  | _, .snoc g node => finiteBooleanDAGComputeWord g ++ finiteBooleanNodeWord node

/-- The generated DAG word is legal in every allowed ambient register. -/
theorem finiteBooleanDAGComputeWord_legal {m n L : ℕ} (g : BooleanDAG m n) (h : m+n ≤ L) :
    finiteWordLegal L (finiteBooleanDAGComputeWord g) = true := by
  induction g generalizing L with
  | nil => simp [finiteBooleanDAGComputeWord, finiteWordLegal]
  | @snoc n g node ih =>
    have hp : m+n ≤ L := by omega
    have ht : m+n < L := by omega
    simp only [finiteBooleanDAGComputeWord, finiteWordLegal, List.all_append, Bool.and_eq_true]
    exact ⟨ih hp, finiteBooleanNodeWord_legal node ht⟩

/-- Exact circuit-level interpretation, hence not merely a basis truth table. -/
theorem finiteBooleanDAGComputeWord_circuit {m n L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ L) :
    finiteCodeCircuit L (finiteBooleanDAGComputeWord g) =
      reflectionCompile (booleanDAGComputeInto g h) := by
  induction g generalizing L with
  | nil => rfl
  | @snoc n g node ih =>
    have hp : m+n ≤ L := by omega
    have ht : m+n < L := by omega
    simp only [finiteBooleanDAGComputeWord, booleanDAGComputeInto, finiteCodeCircuit,
      reflectionCompile, List.map_append]
    change finiteCodeCircuit L (finiteBooleanDAGComputeWord g) ++
        finiteCodeCircuit L (finiteBooleanNodeWord node) =
      reflectionCompile (booleanDAGComputeInto g _) ++ reflectionCompile (booleanNodeSteps node _)
    rw [ih hp, finiteBooleanNodeWord_circuit node ht]

/-- Exact flattened generated length, before any bound is applied. -/
theorem finiteBooleanDAGComputeWord_length_eq {m n L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ L) :
    (finiteBooleanDAGComputeWord g).length = (booleanDAGComputeInto g h).length := by
  induction g generalizing L with
  | nil => rfl
  | @snoc n g node ih =>
    have hp : m+n ≤ L := by omega
    have ht : m+n < L := by omega
    simp only [finiteBooleanDAGComputeWord, booleanDAGComputeInto, List.length_append]
    rw [ih hp, finiteBooleanNodeWord_length_eq node ht]

theorem finiteBooleanDAGComputeWord_length_le {m n : ℕ} (g : BooleanDAG m n) :
    (finiteBooleanDAGComputeWord g).length ≤ 15*n := by
  induction g with
  | nil => simp [finiteBooleanDAGComputeWord]
  | @snoc n g node ih =>
    have hn := finiteBooleanNodeWord_length_le node
    simp only [finiteBooleanDAGComputeWord, List.length_append]
    omega

/-- The real generated word has zero oracle calls and exactly its tag count
many fixed gates; the `15*n` statement is not a host-generation-time claim. -/
theorem finiteBooleanDAGComputeWord_resources {m n L : ℕ} (g : BooleanDAG m n)
    (h : m+n ≤ L) :
    finiteWordLegal L (finiteBooleanDAGComputeWord g) = true ∧
    QueryCount (finiteCodeCircuit L (finiteBooleanDAGComputeWord g)) = 0 ∧
    GateCount (finiteCodeCircuit L (finiteBooleanDAGComputeWord g)) =
      (finiteBooleanDAGComputeWord g).length ∧
    (finiteBooleanDAGComputeWord g).length ≤ 15*n := by
  exact ⟨finiteBooleanDAGComputeWord_legal g h,
    (finiteCodeCircuit_counts L _).1, (finiteCodeCircuit_counts L _).2,
    finiteBooleanDAGComputeWord_length_le g⟩

end QuantumAlgorithmResearch.CouplingWarmStart
