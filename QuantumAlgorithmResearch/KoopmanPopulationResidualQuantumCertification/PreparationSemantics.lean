module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PreparationNative
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm

/-!

The fixed preparation opcodes act on amplitude coordinates. The
computed prefix is stable under both values written to the target.
Consequently the two ladders cancel even on superpositions of data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationSemantics

open InverseFourier PrefixControl PreparationNative Matrix
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo.SU2
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

abbrev State (k : ℕ) := Bits k → WireValues → ℂ

private theorem read_set_same (k : ℕ) (r : Bits k) (i : ℕ) (b : Bool) (hi : i < k) :
    readBit k (setBit k r i b) i = b := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih r.2 i (by omega)

private theorem read_set_other (k : ℕ) (r : Bits k) (i j : ℕ) (b : Bool) (h : j ≠ i) :
    readBit k (setBit k r i b) j = readBit k r j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    cases i <;> cases j <;> try rfl
    · exact (h rfl).elim
    · exact ih r.2 _ _ (fun e => h (congrArg Nat.succ e))

private theorem set_read (k : ℕ) (r : Bits k) (i : ℕ) :
    setBit k r i (readBit k r i) = r := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact Prod.ext rfl (ih r.2 i)

private theorem set_set (k : ℕ) (r : Bits k) (i : ℕ) (a b : Bool) :
    setBit k (setBit k r i a) i b = setBit k r i b := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => exact Prod.ext rfl (ih r.2 i)

noncomputable def applyMatrix {k : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (i : ℕ) (f : State k) (r : Bits k) (a : WireValues) : ℂ :=
  ∑ j, A (finTwoEquiv.symm (readBit k r i)) j * f (setBit k r i (finTwoEquiv j)) a

private theorem apply_one {k : ℕ} (i : ℕ) (f : State k) (r : Bits k) (a : WireValues) :
    applyMatrix 1 i f r a = f r a := by
  classical
  unfold applyMatrix
  simp [Matrix.one_apply, ite_mul, set_read]

private theorem apply_mul {k : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (i : ℕ) (hi : i < k) (f : State k) (r : Bits k) (a : WireValues) :
    applyMatrix A i (applyMatrix B i f) r a = applyMatrix (A*B) i f r a := by
  unfold applyMatrix
  simp only [read_set_same k r i _ hi, Equiv.symm_apply_apply, set_set, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Each opcode is interpreted on the addressed hardware register.
    Reversible gates pull amplitudes back by their own inverse. -/
noncomputable def applyGate {k : ℕ} (f : State k) : Opcode → State k
  | .flag g => fun r a => f r (PrefixControl.applyGate (readBit k r) a g)
  | .localGate i flag letter => fun r a =>
    if a flag then applyMatrix (ctGen letter) i f r a else f r a

noncomputable def execute {k : ℕ} (word : List Opcode) (f : State k) : State k :=
  word.foldl applyGate f

private theorem flag_word {k : ℕ} (l : List PrefixControl.Gate) (f : State k)
    (r : Bits k) (a : WireValues) :
    execute (l.map .flag) f r a = f r (PrefixControl.execute (readBit k r) l.reverse a) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    change execute (l.map .flag) (applyGate f (.flag g)) r a = _
    rw [ih, List.reverse_cons]
    simp only [PrefixControl.execute, List.foldl_append]
    rfl

private theorem local_word {k : ℕ} (i flag : ℕ) (hi : i < k) (l : List (Fin 3))
    (f : State k) (r : Bits k) (a : WireValues) :
    execute (l.reverse.map (.localGate i flag)) f r a =
      if a flag then applyMatrix (ctEval l) i f r a else f r a := by
  induction l generalizing r with
  | nil => simp only [List.reverse_nil, List.map_nil, execute, List.foldl_nil, ctEval_nil, apply_one,
      ite_self]
  | cons g l ih =>
    rw [List.reverse_cons, List.map_append, execute, List.foldl_append]
    change applyGate (execute (l.reverse.map (.localGate i flag)) f) (.localGate i flag g) r a = _
    by_cases h : a flag = true
    · have hh (s : Bits k) : execute (l.reverse.map (.localGate i flag)) f s a =
          applyMatrix (ctEval l) i f s a := (ih s).trans (ite_eq_left h)
      simp only [applyGate, h, ite_true, ctEval_cons]
      calc
        _ = applyMatrix (ctGen g) i (applyMatrix (ctEval l) i f) r a := by
          simp only [applyMatrix, hh]
        _ = _ := apply_mul _ _ i hi f r a
    · simp only [applyGate, ite_eq_right h, ih]

private theorem prepare_inputs {k : ℕ} (p : Placement) (r : Bits k) (b : Bool)
    (hp : ∀ c ∈ p.tests, c.wire ≠ p.target) (a : WireValues) :
    PrefixControl.execute (readBit k (setBit k r p.target b)) (prepare p.tests).1.reverse a =
      PrefixControl.execute (readBit k r) (prepare p.tests).1.reverse a := by
  have h (g : PrefixControl.Gate) (hg : g ∈ (prepare p.tests).1) (a : WireValues) :
      PrefixControl.applyGate (readBit k (setBit k r p.target b)) a g =
        PrefixControl.applyGate (readBit k r) a g := by
    cases g with
    | x i => rfl
    | extend i c =>
      have hc : c ∈ p.tests := by
        have inner (l : List Condition) (start : ℕ)
            (h : PrefixControl.Gate.extend i c ∈ (chain start l).1) : c ∈ l := by
          induction l generalizing start with
          | nil => simp [chain] at h
          | cons v tail ih =>
            simp only [chain, List.mem_cons, PrefixControl.Gate.extend.injEq] at h
            rcases h with ⟨_,rfl⟩ | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih (start+1) h)
        simp only [prepare, List.mem_cons, reduceCtorEq, false_or] at hg
        exact inner p.tests 0 hg
      simp only [PrefixControl.applyGate, Condition.holds, read_set_other k r p.target _ b (hp c hc)]
  have hh (l : List PrefixControl.Gate) (hl : ∀ g ∈ l, g ∈ (prepare p.tests).1)
      (a : WireValues) :
      PrefixControl.execute (readBit k (setBit k r p.target b)) l a =
        PrefixControl.execute (readBit k r) l a := by
    induction l generalizing a with
    | nil => rfl
    | cons g l ih =>
      simp only [PrefixControl.execute, List.foldl_cons]
      rw [h g (hl g (by simp))]
      exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) _
  exact hh _ (fun g hg => List.mem_reverse.mp hg) a

/-- Every emitted segment preserves the starting flag coordinates and
    applies the actual Clifford–T word on the enabled block. -/
theorem emitPlacement_execute {k : ℕ} (rotations : RotationWords) (p : Placement)
    (hi : p.target < k) (hp : ∀ c ∈ p.tests, c.wire ≠ p.target) (f : State k)
    (r : Bits k) (a : WireValues) :
    execute (emitPlacement rotations p) f r a =
      if PrefixControl.execute (readBit k r) (prepare p.tests).1 a (prepare p.tests).2 then
        applyMatrix (ctEval (letters rotations p)) p.target f r a
      else f r a := by
  let prep := prepare p.tests
  let flags := PrefixControl.execute (readBit k r) prep.1 a
  let after := execute (prep.1.map .flag) f
  simp only [emitPlacement, execute, List.foldl_append]
  change execute (prep.1.map Opcode.flag).reverse
    (execute ((letters rotations p).reverse.map (.localGate p.target prep.2)) after) r a = _
  rw [← List.map_reverse, flag_word, List.reverse_reverse, local_word _ _ hi]
  change (if flags prep.2 = true then _ else _) = (if flags prep.2 = true then _ else _)
  have restored (b : Bool) :
      PrefixControl.execute (readBit k (setBit k r p.target b)) prep.1.reverse
        (PrefixControl.execute (readBit k r) prep.1 a) = a := by
    rw [prepare_inputs p r b hp, execute_reverse]
  by_cases h : flags prep.2 = true
  · simp only [h, ite_true, applyMatrix, after, flag_word, restored]
  · rw [ite_eq_right h, ite_eq_right h]
    dsimp only [after]
    rw [flag_word, execute_reverse]

/-- For a clean flag bank the control is the original data predicate. -/
theorem emitPlacement_clean {k : ℕ} (rotations : RotationWords) (p : Placement)
    (hi : p.target < k) (hp : ∀ c ∈ p.tests, c.wire ≠ p.target) (f : State k) (r : Bits k) :
    execute (emitPlacement rotations p) f r (fun _ => false) =
      if p.tests.all (Condition.holds (readBit k r)) then
        applyMatrix (ctEval (letters rotations p)) p.target f r (fun _ => false)
      else f r (fun _ => false) := by
  rw [emitPlacement_execute rotations p hi hp, prepared_flag]

noncomputable def controlMask {I : Type*} [DecidableEq I] (enabled : I → Bool) :
    Matrix I I ℂ :=
  Matrix.diagonal (fun i => if enabled i then 1 else 0)

/-- The spectator includes every data bit except the target, with
    arbitrary additional registers. -/
noncomputable def controlledMatrix {I : Type*} [DecidableEq I] (enabled : I → Bool)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (I × Fin 2) (I × Fin 2) ℂ :=
  controlMask enabled ⊗ₖ A + controlMask (fun i => !(enabled i)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Passing a word through conditional execution retains its matrix
    approximation error, including its relative phase. -/
theorem controlled_error {I : Type*} [Fintype I] [DecidableEq I] (enabled : I → Bool)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖controlledMatrix enabled A - controlledMatrix enabled B‖ ≤ ‖A-B‖ := by
  have h : ‖controlMask enabled‖ ≤ 1 := by
    rw [controlMask, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    cases enabled i <;> simp
  unfold controlledMatrix
  rw [add_sub_add_right_eq_sub, Qatlib.Concepts.ReferenceError.RefTraceError.kronecker_sub_right,
    Qatlib.Concepts.ReferenceError.RefTraceError.l2_norm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) h

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PreparationSemantics
