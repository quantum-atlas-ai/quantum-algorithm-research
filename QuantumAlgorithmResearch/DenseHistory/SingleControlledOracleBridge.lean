import Qatlib.Concepts.LocalMachine.LocalTransport.ControlledQueryCircuit
import QuantumAlgorithmResearch.DenseHistory.FiniteKnownControlConstants
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LCU
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Two old controls, one NEW clean AND bit, and arbitrary data. The sole oracle
token is a call to the supplied CU (or its adjoint), with the old controls as
spectators. Neither known matrix instruction contains U. The chosen physical
order already puts the AND bit at the supplied CU control port: no executed
route/permutation is being assigned zero cost.

The query syntax counts two known MATRIX macros. Each is separately identified
with the existing fifteen-tag Toffoli tensored with data identity, so the
elementary known-tag ledger is thirty. This file does not compile arbitrary
multi-control words or derive CU from bare unknown U.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.SingleControlledOracleBridge

open Matrix Qatlib
open scoped Classical BigOperators

abbrev Labels := Bool × Bool
abbrev Logical (H : Type*) := Labels × H
abbrev Physical (H : Type*) := Labels × (Bool × H)

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Fix the rectangular matrix-product instance before elaborating either
side; the generic Pi HMul instance is not the intended operation. -/
private noncomputable abbrev matmul {X Y Z : Type*} [Fintype Y]
    (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) : Matrix X Z ℂ :=
  @HMul.hMul (Matrix X Y ℂ) (Matrix Y Z ℂ) (Matrix X Z ℂ)
    Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

/-- A finite, oracle-independent AND XOR. The scratch need not be clean for
this permutation's full-space unitarity; clean work is needed for its use as CU. -/
def andFlip (x : Physical H) : Physical H :=
  (x.1, (x.2.1 ^^ (x.1.1 && x.1.2), x.2.2))

omit [Fintype H] [DecidableEq H] in
theorem andFlip_involutive : Function.Involutive (andFlip (H := H)) := by
  rintro ⟨⟨a,b⟩,s,i⟩
  cases a <;> cases b <;> cases s <;> rfl

noncomputable def compute : Matrix (Physical H) (Physical H) ℂ := permMatrix andFlip

theorem compute_unitary : compute (H := H) ∈ Matrix.unitaryGroup (Physical H) ℂ :=
  permMatrix_unitary andFlip_involutive

theorem compute_adjoint : (compute (H := H))ᴴ = compute :=
  permMatrix_conjTranspose andFlip_involutive

theorem compute_square : compute (H := H) * compute = 1 :=
  permMatrix_mul_self andFlip_involutive

/-- The actual clean rectangular frame retains both old controls and all data. -/
noncomputable def frame : Matrix (Physical H) (Logical H) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.1 = false then (1 : Matrix H H ℂ) x.2.2 y.2 else 0

noncomputable def computedFrame : Matrix (Physical H) (Logical H) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.1 = (y.1.1 && y.1.2)
    then (1 : Matrix H H ℂ) x.2.2 y.2 else 0

theorem frame_mulVec (ψ : Qatlib.Foundations.PureStateMath.QState (Logical H)) (ab : Labels) (s : Bool) (i : H) :
    (frame *ᵥ ψ) (ab,(s,i)) = if s then 0 else ψ (ab,i) := by
  rcases ab with ⟨a,b⟩
  cases a <;> cases b <;> cases s <;>
    simp [frame, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply, ite_mul]

set_option maxHeartbeats 800000 in
theorem frame_isometry : matmul ((frame (H := H))ᴴ) frame = 1 := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [matmul, frame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite] <;>
    simp only [eq_comm]

private theorem compute_mul {I : Type*} (M : Matrix (Physical H) I ℂ) :
    matmul compute M = fun x y => M (andFlip x) y := by
  ext x y
  change ApplyGate (permMatrix andFlip) (fun z => M z y) x = M (andFlip x) y
  exact applyGate_permMatrix andFlip_involutive _ _

theorem compute_frame : matmul (compute (H := H)) frame = computedFrame := by
  rw [compute_mul (frame (H := H))]
  ext ⟨⟨a,b⟩,s,i⟩ ⟨⟨c,d⟩,j⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;>
    simp [andFlip, frame, computedFrame, Matrix.one_apply]

theorem uncompute_frame : matmul (compute (H := H)) computedFrame = frame := by
  calc
    _ = matmul compute (matmul compute frame) := by rw [compute_frame]
    _ = matmul (compute * compute) frame := (Matrix.mul_assoc _ _ _).symm
    _ = frame := by rw [compute_square]; exact Matrix.one_mul _

/-- This is the supplied single-CU interface with arbitrary old-control
spectators. It is not controlOracle (controlOracle U). -/
noncomputable def supplied (U : Matrix H H ℂ) : Matrix (Physical H) (Physical H) ℂ :=
  parallelOracle (J := Labels) (controlOracle U)

omit [Fintype H] in
theorem supplied_adjoint (U : Matrix H H ℂ) : (supplied U)ᴴ = supplied Uᴴ := by
  simp only [supplied, parallelOracle_adjoint, controlOracle_adjoint]

theorem supplied_unitary {U : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    supplied U ∈ Matrix.unitaryGroup (Physical H) ℂ :=
  parallelOracle_unitary (controlOracle_unitary hU)

/-- Proof-side desired double-control action on the old registers. -/
noncomputable def reference (U : Matrix H H ℂ) : Matrix (Logical H) (Logical H) ℂ :=
  select (fun ab : Labels => if ab.1 && ab.2 then U else 1)

omit [Fintype H] in
theorem reference_eq_nested (U : Matrix H H ℂ) :
    reference U = (controlOracle (controlOracle U)).submatrix
      (fun x : Logical H => (x.1.1,(x.1.2,x.2)))
      (fun x : Logical H => (x.1.1,(x.1.2,x.2))) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [reference, controlOracle, select, Matrix.one_apply]

private def computedPoint (y : Logical H) : Physical H :=
  (y.1,(y.1.1 && y.1.2,y.2))

omit [Fintype H] in
private theorem computedFrame_column (x : Physical H) (y : Logical H) :
    computedFrame x y = if x = computedPoint y then 1 else 0 := by
  rcases x with ⟨ab,s,i⟩
  rcases y with ⟨cd,j⟩
  by_cases h₁ : ab = cd <;> by_cases h₂ : s = (cd.1 && cd.2) <;>
    by_cases h₃ : i = j <;>
    simp [computedFrame, computedPoint, Matrix.one_apply, Prod.mk.injEq, h₁, h₂, h₃]

omit [Fintype H] in
private theorem computedFrame_row (x : Physical H) (y : Logical H) :
    computedFrame x y = if x.2.1 = (x.1.1 && x.1.2)
      then (if y = (x.1,x.2.2) then 1 else 0) else 0 := by
  rw [computedFrame_column]
  rcases x with ⟨ab,s,i⟩
  rcases y with ⟨cd,j⟩
  by_cases hab : ab = cd
  · subst cd
    by_cases hs : s = (ab.1 && ab.2) <;> by_cases hij : i = j <;>
      simp [computedPoint, Prod.mk.injEq, hs, hij, eq_comm]
  · have hba : cd ≠ ab := Ne.symm hab
    simp [computedPoint, Prod.mk.injEq, hab, hba]

theorem supplied_computedFrame (U : Matrix H H ℂ) :
    matmul (supplied U) computedFrame = matmul computedFrame (reference U) := by
  ext x y
  calc
    _ = supplied U x (computedPoint y) := by
      change (∑ z : Physical H, supplied U x z * computedFrame z y) = _
      simp only [computedFrame_column]
      simp
    _ = if x.2.1 = (x.1.1 && x.1.2)
        then reference U (x.1,x.2.2) y else 0 := by
      rcases x with ⟨ab,s,i⟩
      rcases y with ⟨cd,j⟩
      by_cases hab : ab = cd
      · subst cd
        by_cases hs : s = (ab.1 && ab.2)
        · subst s
          simp [supplied, parallelOracle, controlOracle, select, computedPoint, reference]
        · simp [supplied, parallelOracle, controlOracle, select, computedPoint, hs]
      · simp [supplied, parallelOracle, controlOracle, select, computedPoint, reference, hab]
    _ = matmul computedFrame (reference U) x y := by
      change _ = ∑ z : Logical H, computedFrame x z * reference U z y
      simp only [computedFrame_row]
      by_cases hs : x.2.1 = (x.1.1 && x.1.2) <;> simp [hs]

/-- Operator-product syntax: the rightmost compute acts first. This constructor
does not take U, its entries, or any semantic action law as input. -/
noncomputable def word (backward : Bool) : List (AdjointStep (Physical H)) :=
  [.gate compute, if backward then .backward else .forward, .gate compute]

theorem word_wellFormed (backward : Bool) :
    WellFormedAdjointCircuit (word (H := H) backward) := by
  cases backward <;> simp [word, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff,
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff, Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.backward_cons_iff,
    compute_unitary]

omit [Fintype H] in
theorem word_counts (backward : Bool) :
    adjointQueryCount (word (H := H) backward) = 1 ∧
    adjointGateCount (word (H := H) backward) = 2 := by
  cases backward <;> exact ⟨rfl,rfl⟩

/-- Full-space equality into the clean frame. No projection, postselection,
product-input restriction or assumed scratch restoration enters the proof. -/
theorem word_intertwining (U : Matrix H H ℂ) (backward : Bool) :
    matmul (evaluate (supplied U) (word backward)) frame =
      matmul frame (reference (if backward then Uᴴ else U)) := by
  have core (V : Matrix H H ℂ) :
      matmul (compute * (supplied V * compute)) frame = matmul frame (reference V) := by
    calc
      _ = matmul compute (matmul (supplied V) (matmul compute frame)) := by
        simp only [matmul, Matrix.mul_assoc]
      _ = matmul compute (matmul computedFrame (reference V)) := by
        rw [compute_frame, supplied_computedFrame]
      _ = matmul (matmul compute computedFrame) (reference V) :=
        (Matrix.mul_assoc _ _ _).symm
      _ = matmul frame (reference V) := by rw [uncompute_frame]
  cases backward
  · simpa [word, evaluate, instructionMatrix] using core U
  · simpa [word, evaluate, instructionMatrix, supplied_adjoint] using core Uᴴ

/-- Arbitrary entanglement between both controls and the entire old data is
covered by the same rectangular equality. -/
theorem word_coherent (U : Matrix H H ℂ) (backward : Bool) (ψ : Qatlib.Foundations.PureStateMath.QState (Logical H)) :
    evaluate (supplied U) (word backward) *ᵥ (frame *ᵥ ψ) =
      frame *ᵥ (reference (if backward then Uᴴ else U) *ᵥ ψ) := by
  calc
    _ = matmul (evaluate (supplied U) (word backward)) frame *ᵥ ψ :=
      Matrix.mulVec_mulVec ψ _ _
    _ = matmul frame (reference (if backward then Uᴴ else U)) *ᵥ ψ := by
      rw [word_intertwining]
    _ = _ := (Matrix.mulVec_mulVec ψ _ _).symm

theorem word_unitary {U : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (backward : Bool) :
    evaluate (supplied U) (word backward) ∈ Matrix.unitaryGroup (Physical H) ℂ :=
  (word_wellFormed backward).evaluate_unitary (supplied_unitary hU)

theorem word_literal_adjoint (backward : Bool) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (word (H := H) backward) = word (!backward) := by
  cases backward <;> simp [word, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit, adjointInstruction, compute_adjoint]

theorem inverse_semantics (U : Matrix H H ℂ) (backward : Bool) :
    evaluate (supplied U) (word (!backward)) =
      (evaluate (supplied U) (word backward))ᴴ := by
  rw [← word_literal_adjoint, evaluate_adjointCircuit]

/-! The known-macro/native-tag bridge. Index equivalences below describe the
same physical locations, not additional executed routing operations. -/

def nativeRead : (Reg 3 × H) ≃ Physical H where
  toFun x := ((x.1 0,x.1 1),(x.1 2,x.2))
  invFun x := (FinitePauliCentral.bits x.1.1 x.1.2 x.2.1,x.2.2)
  left_inv := by
    rintro ⟨x,i⟩
    change (FinitePauliCentral.bits (x 0) (x 1) (x 2),i) = (x,i)
    apply Prod.ext
    · funext w
      fin_cases w <;> rfl
    · rfl
  right_inv := by rintro ⟨⟨a,b⟩,s,i⟩; rfl

private theorem update_bits (a b s t : Bool) :
    Function.update (FinitePauliCentral.bits a b s) 2 t =
      FinitePauliCentral.bits a b t := by
  funext w
  fin_cases w <;> simp [FinitePauliCentral.bits, Function.update]

private theorem bits_eq_iff (a b s c d t : Bool) :
    FinitePauliCentral.bits a b s = FinitePauliCentral.bits c d t ↔
      a = c ∧ b = d ∧ s = t := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem native_entry (x y : Reg 3) :
    FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledCNOT x y =
      if x = Function.update y 2 (y 2 ^^ (y 0 && y 1)) then 1 else 0 := by
  have h := congrFun (FiniteKnownControlConstants.controlledCNOT_basis y) x
  rw [run_reflectionCompile] at h
  change ApplyGate (FiniteKnownControlConstants.matrix
    FiniteKnownControlConstants.controlledCNOT) (Qatlib.Foundations.PureStateMath.Ket y) x = _ at h
  simpa [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using h

omit [Fintype H] in
/-- The two oracle-independent macros are actual fifteen-tag Toffolis, with
all H spectators arbitrary, including entanglement and dirty old bits. -/
theorem compute_eq_native :
    compute (H := H) = relabelGate nativeRead
      (TensorGate (FiniteKnownControlConstants.matrix
        FiniteKnownControlConstants.controlledCNOT) (1 : Matrix H H ℂ)) := by
  ext ⟨⟨a,b⟩,s,i⟩ ⟨⟨c,d⟩,t,j⟩
  change (if ((a,b),(s,i)) = ((c,d),(t ^^ (c && d),j)) then (1 : ℂ) else 0) =
    FiniteKnownControlConstants.matrix FiniteKnownControlConstants.controlledCNOT
      (FinitePauliCentral.bits a b s) (FinitePauliCentral.bits c d t) *
      (if i = j then 1 else 0)
  rw [native_entry]
  change (if ((a,b),(s,i)) = ((c,d),(t ^^ (c && d),j)) then (1 : ℂ) else 0) =
    (if FinitePauliCentral.bits a b s =
      Function.update (FinitePauliCentral.bits c d t) 2 (t ^^ (c && d))
      then 1 else 0) * (if i = j then 1 else 0)
  simp only [update_bits, bits_eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Native cost is distinct from the two macro instructions in word_counts.
There is one added clean bit, two AND operations, thirty known tags, no known
oracle queries, and zero extra route operations in this fixed port layout. -/
theorem known_native_resources :
    reflectionLegal (FiniteKnownControlConstants.controlledCNOT.map
      TaylorFiniteInstructions.interpret) ∧
    2 * FiniteKnownControlConstants.controlledCNOT.length = 30 ∧
    QueryCount (reflectionCompile (FiniteKnownControlConstants.controlledCNOT.map
      TaylorFiniteInstructions.interpret)) = 0 := by
  exact ⟨FiniteKnownControlConstants.controlledCNOT_legal,
    by rw [FiniteKnownControlConstants.controlledCNOT_length],
    queryCount_reflectionCompile _⟩

end QuantumAlgorithmResearch.DenseHistory.SingleControlledOracleBridge
