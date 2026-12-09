import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountSlot
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSpliceData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The complete encoded source count array, in seed-major/rank-major/LSB
order. Every leaf is an actual spliced source pipeline; encoded padded seeds
are paid constant-zero blocks. No source truth table or count oracle is input. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace GrandDAGCounts
open GrandDAGBlock GrandDAGScan
variable {b B R J k : ℕ}
abbrev Position (R J : ℕ) := Fin (2^R) × Fin (2^J)
abbrev OutputWidth (R J k : ℕ) := 2^R*(2^J*(k+1))

inductive ArrayWire (b R J k : ℕ) where
  | old (i : Fin b)
  | count (p : Position R J) (i : Fin (k+1))
  deriving DecidableEq

def arrayInitial (b R J k : ℕ) : GrandDAGBlock b (ArrayWire b R J k) :=
  ((GrandDAGBlock.input b).push (.constant false)).select (fun s => match s with
    | .old i => .inl i
    | .count _ _ => .inr ())

private theorem value_arrayInitial_old (x : Reg b) (i : Fin b) :
    (arrayInitial b R J k).value x (.old i) = x i := by simp [arrayInitial]

private theorem value_arrayInitial_count (x : Reg b) (p : Position R J) (i : Fin (k+1)) :
    (arrayInitial b R J k).value x (.count p i) = false := by simp [arrayInitial,Op.value]

def positions (R J : ℕ) : List (Position R J) :=
  (List.finRange (2^R)).product (List.finRange (2^J))

def addSlot (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (p : Position R J) : GrandDAGBlock b (ArrayWire b R J k) :=
  let h := g.splice (slot κ pre prob ratio k hB p.1 p.2) ArrayWire.old
  h.select (fun s => match s with
    | .old i => .inl (.old i)
    | .count q i => if q=p then .inr i else .inl (.count q i))

private theorem value_addSlot_old (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (p : Position R J) (x : Reg b) (i : Fin b) :
    (addSlot κ pre prob ratio k hB g p).value x (.old i) = g.value x (.old i) := by
  simp [addSlot]

private theorem value_addSlot_count (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (p q : Position R J) (x : Reg b) (i : Fin (k+1)) :
    (addSlot κ pre prob ratio k hB g p).value x (.count q i) =
      if q=p then (slot κ pre prob ratio k hB p.1 p.2).value (g.value x ∘ ArrayWire.old) i
      else g.value x (.count q i) := by
  by_cases h : q=p <;> simp [addSlot,h]

def arrayLoop (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) : List (Position R J) → GrandDAGBlock b (ArrayWire b R J k)
  | [] => g
  | p :: ps => arrayLoop κ pre prob ratio k hB (addSlot κ pre prob ratio k hB g p) ps

private theorem value_arrayLoop_old (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (ps : List (Position R J)) (x : Reg b) (i : Fin b) :
    (arrayLoop κ pre prob ratio k hB g ps).value x (.old i) = g.value x (.old i) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih => rw [arrayLoop,ih,value_addSlot_old]

private theorem value_arrayLoop_count (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (ps : List (Position R J)) (x : Reg b)
    (hold : g.value x ∘ ArrayWire.old = x) (q : Position R J) (i : Fin (k+1)) :
    (arrayLoop κ pre prob ratio k hB g ps).value x (.count q i) =
      if q ∈ ps then (slot κ pre prob ratio k hB q.1 q.2).value x i else g.value x (.count q i) := by
  induction ps generalizing g with
  | nil => simp [arrayLoop]
  | cons p ps ih =>
    have ho : (addSlot κ pre prob ratio k hB g p).value x ∘ ArrayWire.old = x := by
      funext j
      rw [Function.comp_apply,value_addSlot_old]
      exact congrFun hold j
    rw [arrayLoop,ih _ ho,value_addSlot_count,hold]
    by_cases hq : q ∈ ps
    · simp [hq]
    · by_cases hp : q=p
      · subst p; simp [hq]
      · simp [hq,hp]

/-- Computable canonical seed-major/rank-major/LSB wire order. -/
def address (i : Fin (OutputWidth R J k)) : Position R J × Fin (k+1) :=
  let a : Fin (2^R) × Fin (2^J*(k+1)) := finProdFinEquiv.symm i
  let d : Fin (2^J) × Fin (k+1) := finProdFinEquiv.symm a.2
  ((a.1,d.1),d.2)

def index (p : Position R J) (i : Fin (k+1)) : Fin (OutputWidth R J k) :=
  finProdFinEquiv (p.1, finProdFinEquiv (p.2,i))

@[simp] theorem address_index (p : Position R J) (i : Fin (k+1)) :
    address (index p i) = (p,i) := by simp [address,index]

@[simp] theorem index_address (i : Fin (OutputWidth R J k)) :
    index (address i).1 (address i).2 = i := by
  change finProdFinEquiv ((finProdFinEquiv.symm i).1,
    finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).2)) = i
  rw [Equiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]

def array (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B) :
    GrandDAGBlock b (Fin (OutputWidth R J k)) :=
  (arrayLoop κ pre prob ratio k hB (arrayInitial b R J k) (positions R J)).select
    (fun i => .count (address i).1 (address i).2)

theorem value_array (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (x : Reg b) (p : Position R J) (i : Fin (k+1)) :
    (array κ pre prob ratio k hB).value x (index p i) = (slot κ pre prob ratio k hB p.1 p.2).value x i := by
  simp only [array,value_select,Function.comp_apply,address_index]
  rw [value_arrayLoop_count]
  · have hm : p ∈ positions R J := by cases p; simp [positions]
    simp only [hm,if_true]
  · funext j
    exact value_arrayInitial_old x j

/-- All encoded r/j slots in the actual full source weight array. -/
theorem value_array_count {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (k : ℕ) (hB : 0 < B) (a : Fin n) (p : Position R J) :
    booleanWordLSBValue (k+1)
      (fun i => (array κ pre prob ratio k hB).value (bits b a.val) (index p i)) =
        if hr : p.1.val < κ then
          GrandNumericalFields.slotCount G P (fields n κ prob ratio) (2^k) a (⟨p.1.val,hr⟩,p.2)
        else 0 := by
  simp only [value_array]
  exact value_slot G P pre prob ratio hflag hraw k hB a p.1 p.2
/-- Every original seed is covered when its capacity fits. This is separate
from the encoded-position theorem, which also describes padded positions. -/
theorem value_array_source {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (hκ : κ ≤ 2^R) (k : ℕ) (hB : 0 < B) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) :
    booleanWordLSBValue (k+1)
      (fun i => (array κ pre prob ratio k hB).value (bits b a.val)
        (index (⟨r.val,lt_of_lt_of_le r.isLt hκ⟩,j) i)) =
      GrandNumericalFields.slotCount G P (fields n κ prob ratio) (2^k) a (r,j) := by
  simpa only [dif_pos r.isLt] using
    value_array_count G P pre prob ratio hflag hraw k hB a
      (⟨r.val,lt_of_lt_of_le r.isLt hκ⟩,j)

private theorem nodes_arrayLoop (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (g : GrandDAGBlock b (ArrayWire b R J k)) (ps : List (Position R J)) :
    (arrayLoop κ pre prob ratio k hB g ps).nodes =
      g.nodes+(ps.map (fun p => (slot κ pre prob ratio k hB p.1 p.2).nodes)).sum := by
  induction ps generalizing g with
  | nil => simp [arrayLoop]
  | cons p ps ih => simp [arrayLoop,ih,addSlot,Nat.add_assoc]

/-- Exact graph construction bill: one initial node and every appended leaf,
including duplicate logical destinations and all padded constant branches. -/
theorem nodes_array (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B) :
    (array κ pre prob ratio k hB).nodes =
      1+((positions R J).map (fun p => (slot κ pre prob ratio k hB p.1 p.2).nodes)).sum := by
  simp [array,nodes_arrayLoop,arrayInitial,GrandDAGBlock.input]

theorem nodes_array_le (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B) :
    (array κ pre prob ratio k hB).nodes ≤ 1+(2^R*2^J)*slotNodeBound pre prob ratio k := by
  have hs : ∀ ps : List (Position R J),
      (ps.map (fun p => (slot κ pre prob ratio k hB p.1 p.2).nodes)).sum ≤
        ps.length*slotNodeBound pre prob ratio k := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := nodes_slot_le κ pre prob ratio k hB p.1 p.2
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  rw [nodes_array]
  have hl : (positions R J).length = 2^R*2^J := by
    change ((List.finRange (2^R)) ×ˢ (List.finRange (2^J))).length = _
    rw [List.length_product]
    simp only [List.length_finRange]
  exact Nat.add_le_add_left (by simpa only [hl] using hs (positions R J)) 1

private def shiftedOutputs (U : ℕ) (t : GrandDAGBlock b (Fin (k+1))) : List ℕ :=
  List.ofFn fun i => let v := (t.out i).val; if v < b then v else U+v

private def outputAddressesFrom (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (U : ℕ) : List (Position R J) → List ℕ
  | [] => []
  | p :: ps =>
    let t := slot κ pre prob ratio k hB p.1 p.2
    shiftedOutputs U t ++ outputAddressesFrom κ pre prob ratio k hB (U+t.nodes) ps

private def outputAddressesLoop (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (U : ℕ) (acc : List ℕ) : List (Position R J) → List ℕ
  | [] => acc.reverse
  | p :: ps =>
    let t := slot κ pre prob ratio k hB p.1 p.2
    outputAddressesLoop κ pre prob ratio k hB (U+t.nodes) ((shiftedOutputs U t).reverse++acc) ps

/-- Finite output-address data for the actual count array. Each slot is built
once in seed/rank order; its complete local output list is shifted by the
current node offset. Input aliases, padded slots and repeated outputs remain.
The accumulator copies only the current chunk, then reverses once at the end.
Slot construction and local output-selector evaluation are still paid work. -/
def outputAddresses (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) : List ℕ :=
  outputAddressesLoop κ pre prob ratio k hB 1 [] (positions R J)

private theorem outputAddressesLoop_eq (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (ps : List (Position R J)) :
    ∀ U acc, outputAddressesLoop κ pre prob ratio k hB U acc ps =
      acc.reverse++outputAddressesFrom κ pre prob ratio k hB U ps := by
  induction ps with
  | nil => intro U acc; simp [outputAddressesLoop,outputAddressesFrom]
  | cons p ps ih =>
    intro U acc
    simp only [outputAddressesLoop,outputAddressesFrom]
    rw [ih]
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc]

private theorem shifted_out_value (g : GrandDAGBlock b (ArrayWire b R J k))
    (t : GrandDAGBlock b (Fin (k+1)))
    (hold : ∀ i, (g.out (.old i)).val = i.val) (i : Fin (k+1)) :
    (booleanSpliceSource (g.out ∘ ArrayWire.old) (t.out i)).val =
      if (t.out i).val < b then (t.out i).val else g.nodes+(t.out i).val := by
  unfold booleanSpliceSource
  by_cases hv : (t.out i).val < b
  · simp only [dif_pos hv,if_pos hv,Fin.val_castLE,Function.comp_apply]
    exact hold ⟨(t.out i).val,hv⟩
  · simp only [dif_neg hv,if_neg hv]
    omega

private theorem out_addSlot_old_val (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (g : GrandDAGBlock b (ArrayWire b R J k))
    (p : Position R J) (i : Fin b) :
    ((addSlot κ pre prob ratio k hB g p).out (.old i)).val = (g.out (.old i)).val := rfl

private theorem out_addSlot_count_ne (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (g : GrandDAGBlock b (ArrayWire b R J k))
    (p q : Position R J) (i : Fin (k+1)) (hqp : q ≠ p) :
    ((addSlot κ pre prob ratio k hB g p).out (.count q i)).val =
      (g.out (.count q i)).val := by
  simp [addSlot,select,splice,hqp]

private theorem out_addSlot_count_self (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (g : GrandDAGBlock b (ArrayWire b R J k))
    (hold : ∀ i, (g.out (.old i)).val = i.val) (p : Position R J) (i : Fin (k+1)) :
    ((addSlot κ pre prob ratio k hB g p).out (.count p i)).val =
      let v := ((slot κ pre prob ratio k hB p.1 p.2).out i).val
      if v < b then v else g.nodes+v := by
  simpa [addSlot,select,splice] using
    shifted_out_value g (slot κ pre prob ratio k hB p.1 p.2) hold i

private theorem out_arrayLoop_count_of_not_mem (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (ps : List (Position R J))
    (g : GrandDAGBlock b (ArrayWire b R J k)) (q : Position R J) (i : Fin (k+1))
    (hq : q ∉ ps) :
    ((arrayLoop κ pre prob ratio k hB g ps).out (.count q i)).val =
      (g.out (.count q i)).val := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons,not_or] at hq
    rw [arrayLoop,ih _ hq.2]
    exact out_addSlot_count_ne κ pre prob ratio k hB g p q i hq.1

private theorem outputAddressesFrom_eq (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (ps : List (Position R J)) :
    ps.Nodup → ∀ g : GrandDAGBlock b (ArrayWire b R J k),
      (∀ i, (g.out (.old i)).val = i.val) →
      outputAddressesFrom κ pre prob ratio k hB g.nodes ps =
        ps.flatMap (fun p => List.ofFn fun i : Fin (k+1) =>
          ((arrayLoop κ pre prob ratio k hB g ps).out (.count p i)).val) := by
  induction ps with
  | nil => intro _ g _; simp [outputAddressesFrom]
  | cons p ps ih =>
    intro hnd g hold
    have hn := List.nodup_cons.mp hnd
    let next := addSlot κ pre prob ratio k hB g p
    have hnext : ∀ i, (next.out (.old i)).val = i.val := by
      intro i
      exact (out_addSlot_old_val κ pre prob ratio k hB g p i).trans (hold i)
    have hhead : shiftedOutputs g.nodes (slot κ pre prob ratio k hB p.1 p.2) =
        List.ofFn (fun i : Fin (k+1) =>
          ((arrayLoop κ pre prob ratio k hB next ps).out (.count p i)).val) := by
      unfold shiftedOutputs
      apply congrArg (fun f : Fin (k+1) → ℕ => List.ofFn f)
      funext i
      rw [out_arrayLoop_count_of_not_mem κ pre prob ratio k hB ps next p i hn.1]
      exact (out_addSlot_count_self κ pre prob ratio k hB g hold p i).symm
    calc
      outputAddressesFrom κ pre prob ratio k hB g.nodes (p::ps) =
          shiftedOutputs g.nodes (slot κ pre prob ratio k hB p.1 p.2) ++
            outputAddressesFrom κ pre prob ratio k hB next.nodes ps := rfl
      _ = List.ofFn (fun i : Fin (k+1) =>
            ((arrayLoop κ pre prob ratio k hB next ps).out (.count p i)).val) ++
          ps.flatMap (fun q => List.ofFn fun i : Fin (k+1) =>
            ((arrayLoop κ pre prob ratio k hB next ps).out (.count q i)).val) := by
        rw [hhead,ih hn.2 next hnext]
      _ = _ := rfl

private theorem ofFn_mul_flatMap (a d : ℕ) (f : Fin (a*d) → ℕ) :
    List.ofFn f = (List.finRange a).flatMap (fun r : Fin a =>
      List.ofFn fun j : Fin d => f (finProdFinEquiv (r,j))) := by
  rw [List.ofFn_mul]
  rw [List.ofFn_eq_map]
  rw [← List.flatMap_def]
  apply congrArg (fun h : Fin a → List ℕ => (List.finRange a).flatMap h)
  funext r
  apply congrArg (fun h : Fin d → ℕ => List.ofFn h)
  funext j
  apply congrArg f
  apply Fin.ext
  change r.val*d+j.val = j.val+d*r.val
  ac_rfl

private theorem positions_flatMap_ofFn (f : Fin (OutputWidth R J k) → ℕ) :
    (positions R J).flatMap (fun p => List.ofFn fun i : Fin (k+1) => f (index p i)) =
      List.ofFn f := by
  rw [ofFn_mul_flatMap (2^R) (2^J*(k+1)) f]
  simp only [positions,List.product,List.flatMap_assoc,List.flatMap_map]
  apply congrArg (fun h : Fin (2^R) → List ℕ => (List.finRange (2^R)).flatMap h)
  funext r
  rw [ofFn_mul_flatMap (2^J) (k+1)
    (fun j : Fin (2^J*(k+1)) => f (finProdFinEquiv (r,j)))]
  rfl

/-- Exact output-wire data of the original array, in its canonical
seed/rank/LSB order. This concerns addresses, rather than Boolean values;
all output aliases and padded-slot addresses are retained. -/
theorem outputAddresses_eq (κ : ℕ) (pre : Preimage b R J)
    (prob : GrandDAGBlock R (Fin (2*B))) (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) :
    outputAddresses κ pre prob ratio k hB = List.ofFn (fun i : Fin (OutputWidth R J k) =>
      ((array κ pre prob ratio k hB).out i).val) := by
  have hn : (positions R J).Nodup :=
    (List.nodup_finRange (2^R)).product (List.nodup_finRange (2^J))
  have hf := outputAddressesFrom_eq κ pre prob ratio k hB (positions R J) hn
    (arrayInitial b R J k) (fun _ => rfl)
  have hi : (arrayInitial b R J k).nodes = 1 := rfl
  calc
    outputAddresses κ pre prob ratio k hB =
        outputAddressesFrom κ pre prob ratio k hB 1 (positions R J) := by
      simp only [outputAddresses,outputAddressesLoop_eq,List.reverse_nil,List.nil_append]
    _ = (positions R J).flatMap (fun p => List.ofFn fun i : Fin (k+1) =>
          ((array κ pre prob ratio k hB).out (index p i)).val) := by
      simpa only [array,select,Function.comp_apply,address_index,hi] using hf
    _ = _ := positions_flatMap_ofFn (R:=R) (J:=J) (k:=k)
      (fun i : Fin (OutputWidth R J k) => ((array κ pre prob ratio k hB).out i).val)
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
