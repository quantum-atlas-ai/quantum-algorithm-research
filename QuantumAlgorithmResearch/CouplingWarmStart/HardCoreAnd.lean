import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreRegister
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreNeighbors
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# The actual neighborhood AND DAG and its complete workspace invariant

Frozen contract `SW-HC-AND`: the source register consists of n data bits followed
by one environment bit. A constant-true node is followed by a negation and an
AND for every supplied neighbor. The recursive definition processes the tail
before the head; this changes no conjunction and retains every shared node.
There are exactly `2 * L.length + 1` work bits and the actual existing DAG
compute list has length `1 + 17 * L.length`.

Every work bit, not merely the final flag, depends only on the listed neighbor
bits. Thus the real middle Fredkin operation on data/environment turns the
computed state into the computed state for the swapped source, with the same
work. This is the premise needed for actual inverse computation, not an assumed
clean-output certificate. No legality restriction on the data string is used.
No finite-tag compiler, inverse-word execution, or bit-time fee is proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- A literal shared DAG, built without a truth table, choice, or matrix oracle. -/
def hcAndDAG : (L : List (Fin n)) → BooleanDAG (n+1) (2*L.length+1)
  | [] => .snoc .nil (.constant true)
  | u :: L =>
    let g := hcAndDAG L
    let g₁ := g.snoc (.neg ⟨u.val, by have := u.isLt; omega⟩)
    let g₂ := g₁.snoc (.conj ⟨n+1+2*L.length, by omega⟩ ⟨n+1+(2*L.length+1), by omega⟩)
    by simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc] using g₂

/-- Canonical width, matching the existing DAG input and computed-state definitions. -/
def hcGateWidth (n d : ℕ) : ℕ := (n+1)+(2*d+1)+0

/-- Data occupies the first n positions and the environment the last source position. -/
def hcGateSource (z : Reg n × Fin 2) : Reg (n+1) :=
  Fin.lastCases (boolEquivFin2.symm z.2) z.1

/-- Literal clean work appended to the actual source bits. -/
def hcGateInput (L : List (Fin n)) (z : Reg n × Fin 2) : Reg (hcGateWidth n L.length) :=
  booleanDAGInput (n+1) (2*L.length+1) 0 (hcGateSource z) (ZeroStr 0)

/-- The actual evaluated nodes of the same neighborhood DAG. -/
def hcGateComputed (L : List (Fin n)) (z : Reg n × Fin 2) : Reg (hcGateWidth n L.length) :=
  booleanDAGComputed (hcAndDAG L) 0 (hcGateSource z) (ZeroStr 0)

def hcGateDataWire (L : List (Fin n)) (u : Fin n) : Fin (hcGateWidth n L.length) :=
  ⟨u.val, by have := u.isLt; unfold hcGateWidth; omega⟩

def hcGateEnvWire (L : List (Fin n)) : Fin (hcGateWidth n L.length) :=
  ⟨n, by unfold hcGateWidth; omega⟩

def hcGateFlagWire (L : List (Fin n)) : Fin (hcGateWidth n L.length) :=
  ⟨n+1+2*L.length, by unfold hcGateWidth; omega⟩

def hcAndFlag (L : List (Fin n)) : Fin ((n+1)+(2*L.length+1)) :=
  ⟨n+1+2*L.length, by omega⟩

/-- The middle basis operation swaps the two saved original values, leaving all work untouched. -/
def hcMiddleFredkin (L : List (Fin n)) (v : Fin n)
    (x : Reg (hcGateWidth n L.length)) : Reg (hcGateWidth n L.length) :=
  if x (hcGateFlagWire L) then
    Function.update (Function.update x (hcGateDataWire L v) (x (hcGateEnvWire L)))
      (hcGateEnvWire L) (x (hcGateDataWire L v))
  else x

private theorem hcAnd_snoc_value {m k : ℕ} (g : BooleanDAG m k)
    (node : BooleanNode (m+k)) (x : Reg m) (j : Fin (m+(k+1))) :
    booleanDAGValue (g.snoc node) x j =
      if hj : j.val < m+k then booleanDAGValue g x ⟨j.val,hj⟩
      else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [booleanDAGValue]

private theorem hcAnd_any_input {m k : ℕ} (g : BooleanDAG m k)
    (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc k g node ih =>
    change booleanDAGValue (g.snoc node) x (Fin.castSucc (Fin.castLE (Nat.le_add_right m k) j)) = x j
    simpa only [booleanDAGValue, Fin.lastCases_castSucc] using ih

private theorem hcAnd_input_value (L : List (Fin n)) (x : Reg (n+1))
    (j : ℕ) (hj : j < n+1) :
    booleanDAGValue (hcAndDAG L) x ⟨j, by omega⟩ = x ⟨j,hj⟩ :=
  hcAnd_any_input (hcAndDAG L) x ⟨j,hj⟩

private theorem hcAnd_cons_old (u : Fin n) (L : List (Fin n)) (x : Reg (n+1))
    (j : ℕ) (hj : j < (n+1)+(2*L.length+1)) :
    booleanDAGValue (hcAndDAG (u::L)) x ⟨j, by simp only [List.length_cons]; omega⟩ =
      booleanDAGValue (hcAndDAG L) x ⟨j,hj⟩ := by
  simp (disch := omega) [hcAndDAG, List.length_cons, Nat.mul_succ, Nat.add_assoc,
    hcAnd_snoc_value]
  split_ifs <;> first | rfl | omega

private theorem hcAnd_cons_neg (u : Fin n) (L : List (Fin n)) (x : Reg (n+1)) :
    booleanDAGValue (hcAndDAG (u::L)) x
      ⟨(n+1)+(2*L.length+1), by simp only [List.length_cons]; omega⟩ =
      !(x (Fin.castSucc u)) := by
  simp (disch := omega) [hcAndDAG, List.length_cons, Nat.mul_succ, Nat.add_assoc,
    hcAnd_snoc_value, booleanNodeValue, hcAnd_input_value]
  rfl

private theorem hcAnd_flag_cons (u : Fin n) (L : List (Fin n)) (x : Reg (n+1)) :
    booleanDAGValue (hcAndDAG (u::L)) x (hcAndFlag (u::L)) =
      (booleanDAGValue (hcAndDAG L) x (hcAndFlag L) && !(x (Fin.castSucc u))) := by
  simp (disch := omega) [hcAndDAG, hcAndFlag, List.length_cons, Nat.mul_succ, Nat.add_assoc,
    hcAnd_snoc_value, booleanNodeValue, hcAnd_input_value]
  rfl

/-- The actual final node computes the input-list conjunction, despite tail-first construction. -/
theorem hcAnd_flag_value (L : List (Fin n)) (x : Reg (n+1)) :
    booleanDAGValue (hcAndDAG L) x (hcAndFlag L) = L.all (fun u => !(x (Fin.castSucc u))) := by
  induction L with
  | nil => simp [hcAndDAG, hcAndFlag, hcAnd_snoc_value, booleanNodeValue]
  | cons u L ih => rw [hcAnd_flag_cons, ih, List.all_cons, Bool.and_comm]

private theorem hcAnd_all_agree (L : List (Fin n)) (x y : Reg (n+1))
    (h : ∀ u ∈ L, x (Fin.castSucc u) = y (Fin.castSucc u)) :
    L.all (fun u => !(x (Fin.castSucc u))) = L.all (fun u => !(y (Fin.castSucc u))) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.all_cons, List.all_cons, h u (by simp), ih (fun a ha => h a (by simp [ha]))]

/-- Every workspace node has the same value whenever all supplied neighbor inputs agree.
The input coordinates themselves need not agree and are deliberately excluded. -/
theorem hcAnd_workspace_agree (L : List (Fin n)) (x y : Reg (n+1))
    (h : ∀ u ∈ L, x (Fin.castSucc u) = y (Fin.castSucc u))
    (j : Fin ((n+1)+(2*L.length+1))) (hj : n+1 ≤ j.val) :
    booleanDAGValue (hcAndDAG L) x j = booleanDAGValue (hcAndDAG L) y j := by
  induction L with
  | nil =>
    have he : j = hcAndFlag ([] : List (Fin n)) := by
      apply Fin.ext
      have := j.isLt
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at this
      dsimp [hcAndFlag]
      omega
    rw [he, hcAnd_flag_value, hcAnd_flag_value]
    rfl
  | cons u L ih =>
    by_cases hold : j.val < (n+1)+(2*L.length+1)
    · calc
        _ = booleanDAGValue (hcAndDAG L) x ⟨j.val,hold⟩ := hcAnd_cons_old u L x j.val hold
        _ = booleanDAGValue (hcAndDAG L) y ⟨j.val,hold⟩ :=
          ih (fun a ha => h a (by simp [ha])) ⟨j.val,hold⟩ hj
        _ = _ := (hcAnd_cons_old u L y j.val hold).symm
    · by_cases hneg : j.val = (n+1)+(2*L.length+1)
      · have he : j = ⟨(n+1)+(2*L.length+1), by simp only [List.length_cons]; omega⟩ := Fin.ext hneg
        rw [he, hcAnd_cons_neg, hcAnd_cons_neg, h u (by simp)]
      · have he : j = hcAndFlag (u::L) := by
          apply Fin.ext
          have := j.isLt
          simp only [List.length_cons] at this
          dsimp [hcAndFlag]
          omega
        rw [he, hcAnd_flag_value, hcAnd_flag_value]
        exact hcAnd_all_agree (u::L) x y h

private theorem hcAnd_computeInto_length (L : List (Fin n)) (W : ℕ)
    (hW : (n+1)+(2*L.length+1) ≤ W) :
    (booleanDAGComputeInto (hcAndDAG L) hW).length = 1+17*L.length := by
  induction L generalizing W with
  | nil => simp [hcAndDAG, booleanDAGComputeInto, booleanNodeSteps]
  | cons u L ih =>
    simp (disch := omega) [hcAndDAG, List.length_cons, Nat.mul_succ, Nat.add_assoc,
      booleanDAGComputeInto, List.length_append, booleanNodeSteps,
      toffoliLocalSteps_length, ih]

/-- Exact count of the existing real compute list, not the generic DAG upper bound. -/
theorem hcAnd_compute_length (L : List (Fin n)) :
    (booleanDAGCompute (hcAndDAG L) 0).length = 1+17*L.length :=
  hcAnd_computeInto_length L _ _

@[simp] theorem hcGateSource_data (z : Reg n × Fin 2) (u : Fin n) :
    hcGateSource z (Fin.castSucc u) = z.1 u := by simp [hcGateSource]

@[simp] theorem hcGateSource_env (z : Reg n × Fin 2) :
    hcGateSource z (Fin.last n) = boolEquivFin2.symm z.2 := by simp [hcGateSource]

@[simp] theorem hcGateInput_data (L : List (Fin n)) (z : Reg n × Fin 2) (u : Fin n) :
    hcGateInput L z (hcGateDataWire L u) = z.1 u := by
  simp only [hcGateInput, booleanDAGInput, hcGateDataWire]
  rw [dif_pos (by have := u.isLt; omega)]
  exact hcGateSource_data z u

@[simp] theorem hcGateInput_env (L : List (Fin n)) (z : Reg n × Fin 2) :
    hcGateInput L z (hcGateEnvWire L) = boolEquivFin2.symm z.2 := by
  simp only [hcGateInput, booleanDAGInput, hcGateEnvWire]
  rw [dif_pos (by omega)]
  exact hcGateSource_env z

@[simp] theorem hcGateInput_flag (L : List (Fin n)) (z : Reg n × Fin 2) :
    hcGateInput L z (hcGateFlagWire L) = false := by
  simp only [hcGateInput, booleanDAGInput, hcGateFlagWire]
  rw [dif_neg (by omega), dif_pos (by omega)]

theorem hcGateComputed_value (L : List (Fin n)) (z : Reg n × Fin 2)
    (i : Fin (hcGateWidth n L.length)) :
    hcGateComputed L z i = booleanDAGValue (hcAndDAG L) (hcGateSource z) i := by
  simp [hcGateComputed, booleanDAGComputed]

@[simp] theorem hcGateComputed_data (L : List (Fin n)) (z : Reg n × Fin 2) (u : Fin n) :
    hcGateComputed L z (hcGateDataWire L u) = z.1 u := by
  rw [hcGateComputed_value]
  change booleanDAGValue (hcAndDAG L) (hcGateSource z) ⟨u.val, _⟩ = _
  rw [hcAnd_input_value L (hcGateSource z) u.val (by have := u.isLt; omega)]
  exact hcGateSource_data z u

@[simp] theorem hcGateComputed_env (L : List (Fin n)) (z : Reg n × Fin 2) :
    hcGateComputed L z (hcGateEnvWire L) = boolEquivFin2.symm z.2 := by
  rw [hcGateComputed_value]
  change booleanDAGValue (hcAndDAG L) (hcGateSource z) ⟨n, _⟩ = _
  rw [hcAnd_input_value L (hcGateSource z) n (by omega)]
  exact hcGateSource_env z

/-- The final actual work bit is exactly the full input-list AND. -/
@[simp] theorem hcGateComputed_flag (L : List (Fin n)) (z : Reg n × Fin 2) :
    hcGateComputed L z (hcGateFlagWire L) = L.all (fun u => !(z.1 u)) := by
  rw [hcGateComputed_value]
  change booleanDAGValue (hcAndDAG L) (hcGateSource z) (hcAndFlag L) = _
  simp only [hcAnd_flag_value, hcGateSource_data]

/-- The full computed workspace is independent of every unlisted source coordinate. -/
theorem hcGateComputed_workspace_agree (L : List (Fin n)) (z z' : Reg n × Fin 2)
    (h : ∀ u ∈ L, z.1 u = z'.1 u) (i : Fin (hcGateWidth n L.length))
    (hi : n+1 ≤ i.val) : hcGateComputed L z i = hcGateComputed L z' i := by
  rw [hcGateComputed_value, hcGateComputed_value]
  apply hcAnd_workspace_agree L (hcGateSource z) (hcGateSource z') _ i hi
  intro u hu
  simpa only [hcGateSource_data] using h u hu

theorem hcGateDataWire_ne_env (L : List (Fin n)) (v : Fin n) :
    hcGateDataWire L v ≠ hcGateEnvWire L := by
  intro h
  have hv := v.isLt
  have hval := congrArg Fin.val h
  dsimp [hcGateDataWire, hcGateEnvWire] at hval
  omega

theorem hcGateFlagWire_ne_data (L : List (Fin n)) (v : Fin n) :
    hcGateFlagWire L ≠ hcGateDataWire L v := by
  intro h
  have hv := v.isLt
  have hval := congrArg Fin.val h
  dsimp [hcGateDataWire, hcGateFlagWire] at hval
  omega

theorem hcGateFlagWire_ne_env (L : List (Fin n)) :
    hcGateFlagWire L ≠ hcGateEnvWire L := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [hcGateEnvWire, hcGateFlagWire] at hval
  omega

/-- The computed flag is the graph's real neighborhood predicate when the input list is complete. -/
theorem hcGateComputed_flag_eq_free (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (z : Reg n × Fin 2) : hcGateComputed L z (hcGateFlagWire L) = hcFreeBit G v z.1 := by
  rw [hcGateComputed_flag, ← hcNeighborScan_result]
  exact hcNeighborScan_eq_free G v L hmem z.1

/-- The actual middle swap changes the source but retains the entire correctly computed work.
No legality assumption on the original data and no assumed clean-output equation is used. -/
theorem hcMiddleFredkin_computed (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (z : Reg n × Fin 2) :
    hcMiddleFredkin L v (hcGateComputed L z) = hcGateComputed L (hcFullSwapBasis G v z) := by
  by_cases hf : hcFree G v z.1
  · have hflag : hcGateComputed L z (hcGateFlagWire L) = true := by
      rw [hcGateComputed_flag_eq_free G v L hmem]
      simp [hcFreeBit, hf]
    rw [hcMiddleFredkin, if_pos hflag, hcFullSwapBasis, if_pos hf]
    funext i
    by_cases hiv : i = hcGateDataWire L v
    · subst i
      rw [Function.update_of_ne (hcGateDataWire_ne_env L v), Function.update_self,
        hcGateComputed_env, hcGateComputed_data]
      simp
    · by_cases hie : i = hcGateEnvWire L
      · subst i
        rw [Function.update_self, hcGateComputed_data, hcGateComputed_env]
        simp
      · rw [Function.update_of_ne hie, Function.update_of_ne hiv]
        by_cases hiwork : n+1 ≤ i.val
        · apply hcGateComputed_workspace_agree L z _ _ i hiwork
          intro u hu
          have huv : u ≠ v := ((hmem u).mp hu).ne'
          simp [Function.update_of_ne huv]
        · have hin : i.val < n := by
            have hne : i.val ≠ n := by
              intro hval
              exact hie (Fin.ext hval)
            omega
          let u : Fin n := ⟨i.val,hin⟩
          have hiData : i = hcGateDataWire L u := Fin.ext rfl
          have huv : u ≠ v := by
            intro he
            apply hiv
            rw [hiData, he]
          rw [hiData, hcGateComputed_data, hcGateComputed_data]
          simp [Function.update_of_ne huv]
  · have hflag : hcGateComputed L z (hcGateFlagWire L) = false := by
      rw [hcGateComputed_flag_eq_free G v L hmem]
      simp [hcFreeBit, hf]
    have hnot : ¬ hcGateComputed L z (hcGateFlagWire L) = true := by
      rw [hflag]
      decide
    rw [hcMiddleFredkin, if_neg hnot, hcFullSwapBasis, if_neg hf]

end QuantumAlgorithmResearch.CouplingWarmStart
