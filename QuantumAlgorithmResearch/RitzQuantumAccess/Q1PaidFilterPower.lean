import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PaidFilterHistoryStep
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! Elementary paid powers. Each round runs the actual old
word and one actual Boolean checker. Only the checker node bank is shared;
all d history flags remain in the physical register. Frozen freshLift is used
only for mathematical semantics, and none of its macro fees are used. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterPower
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

abbrev width {W : ℕ} (p : BooleanDAGWord W 1) (d : ℕ) := PaidFilterHistoryStep.width p d
noncomputable def wordFor {W d : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (js : List (Fin d)) : List (ReflectionGate (width p d)) :=
  (js.map (fun j => PaidFilterHistoryStep.steps p j gs)).flatten
noncomputable def wholeWord {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (d : ℕ) : List (ReflectionGate (width p d)) :=
  (List.ofFn (fun j : Fin d => PaidFilterHistoryStep.steps p j gs)).flatten
noncomputable def frame {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (d : ℕ) (e : I → Reg W) : Matrix (Reg (width p d)) I ℂ :=
  let A : Matrix (Reg (width p d)) (Reg d × Reg W) ℂ := PaidFilterHistoryStep.H p d
  let B : Matrix (Reg d × Reg W) (Reg W) ℂ := encodingFiber (fun _ : Fin d => false)
  let E : Matrix (Reg W) I ℂ := finiteBasisPadding e
  A * B * E

/-- The complete power input is literal basis padding: old data is retained,
with graph and all history bits zero. This exposes the physical address for
composing words with independent work banks. -/
theorem frame_eq_padding {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (d : ℕ) (e : I → Reg W) :
    frame p d e=finiteBasisPadding
      (fun i => PaidFilterHistoryStep.address p ((fun _ : Fin d => false),e i)) := by
  ext x i
  change ((PaidFilterHistoryStep.H p d *
    (encodingFiber (fun _ : Fin d => false) : Matrix (Reg d × Reg W) (Reg W) ℂ)) *
    finiteBasisPadding e) x i=_
  rw [Matrix.mul_apply]
  simp only [finiteBasisPadding]
  rw [sum_fiber_mul_right]
  rw [Matrix.mul_apply]
  simp only [encodingFiber_apply]
  rw [sum_fiber_mul_right]
  rfl

theorem wordFor_intertwine {W d : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (js : List (Fin d)) :
    reflectionProgramMatrix (wordFor p gs js) * PaidFilterHistoryStep.H p d =
      PaidFilterHistoryStep.H p d *
        (js.map (fun j => Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs))).foldl
          (fun acc A => A*acc) 1 := by
  induction js with
  | nil => simp [wordFor,reflectionProgramMatrix]
  | cons j js ih =>
    simp only [wordFor,List.map_cons,List.flatten_cons,reflectionProgramMatrix_append,List.foldl_cons]
    rw [Qatlib.Concepts.OperatorAccess.EncodedAccess.positiveMacro_fold_acc,Matrix.mul_one]
    calc
      _ = reflectionProgramMatrix (wordFor p gs js) *
          (PaidFilterHistoryStep.H p d * Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs)) := by
        rw [Matrix.mul_assoc,PaidFilterHistoryStep.step_intertwine p j gs hgs]
        rfl
      _ = _ := by rw [←Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem whole_intertwine {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (d : ℕ) :
    reflectionProgramMatrix (wholeWord p gs d) * PaidFilterHistoryStep.H p d =
      PaidFilterHistoryStep.H p d *
        (List.ofFn (fun j : Fin d => Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs))).foldl
          (fun acc A => A*acc) 1 := by
  simpa only [wordFor,wholeWord,List.map_ofFn,Function.comp_def] using
    wordFor_intertwine p gs hgs (List.ofFn (fun j : Fin d => j))

theorem frame_isometry {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (d : ℕ) (e : I → Reg W) (he : Function.Injective e) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame p d e) := by
  let A : Matrix (Reg (width p d)) (Reg d × Reg W) ℂ := PaidFilterHistoryStep.H p d
  let B : Matrix (Reg d × Reg W) (Reg W) ℂ := encodingFiber (fun _ : Fin d => false)
  let E : Matrix (Reg W) I ℂ := finiteBasisPadding e
  have hA : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry A := PaidFilterHistoryStep.H_isometry p d
  have hB : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry B := encodingFiber_isIsometry (I := Reg W) (fun _ : Fin d => false)
  have hE : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E := finiteBasisPadding_isometry e he
  have hAB := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (P := A) (L := B) hA hB
  have hABE := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (P := A*B) (L := E) hAB hE
  exact hABE

private theorem false_corner {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber false) (PaidFilterHistoryStep.V p gs) (encodingFiber false) =
      Matrix.diagonal (fun x => if PaidFilterSquare.bit p x then (0:ℂ) else 1) *
        reflectionProgramMatrix gs := by
  ext x y
  rw [compress_encodingFiber_eq,Matrix.diagonal_mul]
  cases hb : PaidFilterSquare.bit p x <;> simp [PaidFilterHistoryStep.V,hb]

/-- Any list of distinct retained history flags gives the corresponding power.
Unused flags stay zero; material failure work is retained.  This is the
branch consumer for a SELECT word and does not assume code preservation. -/
theorem wordFor_corner {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x))
    (d : ℕ) (js : List (Fin d)) (hjs : js.Nodup) :
    (frame p d e)ᴴ * reflectionProgramMatrix (wordFor p gs js) * frame p d e =
      ((finiteBasisPadding e)ᴴ * reflectionProgramMatrix gs * finiteBasisPadding e)^js.length := by
  let E := finiteBasisPadding e
  let U := reflectionProgramMatrix gs
  let D := Matrix.diagonal (fun x => if PaidFilterSquare.bit p x then (0:ℂ) else 1)
  let T := Eᴴ*U*E
  let B : Matrix (Reg d × Reg W) (Reg W) ℂ := encodingFiber (fun _ : Fin d => false)
  let L := (js.map (fun j => Qatlib.Concepts.OperatorAccess.EncodedAccess.freshLift j (PaidFilterHistoryStep.V p gs))).foldl
    (fun acc A => A*acc) 1
  have hD : D=E*Eᴴ := by
    change D=finiteBasisPadding e*(finiteBasisPadding e)ᴴ
    rw [PaidFilterSquare.padding_image_projector e he]
    apply congrArg Matrix.diagonal
    funext x
    rw [hbit x]
    by_cases hx : ∃ i, e i=x <;> simp [hx]
  have hc : Qatlib.Concepts.Execution.WorkspaceCP.compress (encodingFiber false) (PaidFilterHistoryStep.V p gs)
      (encodingFiber false)=D*U := false_corner p gs
  have hf : Bᴴ*L*B=(D*U)^js.length := by
    have h := Qatlib.Concepts.OperatorAccess.EncodedAccess.fresh_product_corner js hjs false (PaidFilterHistoryStep.V p gs)
    rw [hc] at h
    simpa only [Qatlib.Concepts.Execution.WorkspaceCP.compress] using h
  have hR : (D*U)*E=E*T := by rw [hD]; simp only [T,Matrix.mul_assoc]
  have hp : ∀ r : ℕ, (D*U)^r*E=E*T^r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        (D*U)^(r+1)*E = (D*U)^r*((D*U)*E) := by rw [pow_succ,Matrix.mul_assoc]
        _ = E*(T^r*T) := by rw [hR,←Matrix.mul_assoc,ih,Matrix.mul_assoc]
        _ = E*T^(r+1) := by rw [pow_succ]
  have hi : reflectionProgramMatrix (wordFor p gs js) * PaidFilterHistoryStep.H p d =
      PaidFilterHistoryStep.H p d * L := wordFor_intertwine p gs hgs js
  have heE : Eᴴ*E=1 := finiteBasisPadding_isometry e he
  change (PaidFilterHistoryStep.H p d*B*E)ᴴ * reflectionProgramMatrix (wordFor p gs js) *
    (PaidFilterHistoryStep.H p d*B*E)=T^js.length
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  calc
    _ = Eᴴ*Bᴴ*((PaidFilterHistoryStep.H p d)ᴴ*
        (reflectionProgramMatrix (wordFor p gs js)*PaidFilterHistoryStep.H p d))*B*E := by
      simp only [Matrix.mul_assoc]
    _ = Eᴴ*(Bᴴ*L*B)*E := by
      rw [hi,←Matrix.mul_assoc (PaidFilterHistoryStep.H p d)ᴴ (PaidFilterHistoryStep.H p d) L,
        PaidFilterHistoryStep.H_isometry,Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    _ = Eᴴ*(D*U)^js.length*E := by rw [hf]
    _ = T^js.length := by rw [Matrix.mul_assoc,hp,←Matrix.mul_assoc,heE,Matrix.one_mul]

/-- The literal d-round word retains the original public contract. -/
theorem power_corner {I : Type} [Fintype I] [DecidableEq I] {W : ℕ}
    (p : BooleanDAGWord W 1) (e : I → Reg W) (he : Function.Injective e)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs)
    (hbit : ∀ x, PaidFilterSquare.bit p x=decide (¬∃ i, e i=x)) (d : ℕ) :
    (frame p d e)ᴴ * reflectionProgramMatrix (wholeWord p gs d) * frame p d e =
      ((finiteBasisPadding e)ᴴ * reflectionProgramMatrix gs * finiteBasisPadding e)^d := by
  simpa only [wordFor,wholeWord,List.map_ofFn,Function.comp_def,List.length_ofFn] using
    wordFor_corner p e he gs hgs hbit d (List.ofFn (fun j : Fin d => j))
      (List.nodup_ofFn.mpr Function.injective_id)

theorem wordFor_resources {W d : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (js : List (Fin d)) :
    reflectionLegal (wordFor p gs js) ∧
      (wordFor p gs js).length=js.length*(gs.length+(PaidFilterSquare.checkSteps p).length) := by
  induction js with
  | nil => simp [wordFor,reflectionLegal]
  | cons j js ih =>
    have hj := PaidFilterHistoryStep.resources p j gs hgs
    constructor
    · simpa only [wordFor,List.map_cons,List.flatten_cons,reflectionLegal_append] using
        And.intro hj.1 ih.1
    · change (PaidFilterHistoryStep.steps p j gs ++ wordFor p gs js).length=
        (js.length+1)*(gs.length+(PaidFilterSquare.checkSteps p).length)
      rw [List.length_append,hj.2.1,ih.2,Nat.add_mul,one_mul]
      omega

/-- Every round, including the last, pays for the real checker expansion. -/
theorem resources {W : ℕ} (p : BooleanDAGWord W 1)
    (gs : List (ReflectionGate W)) (hgs : reflectionLegal gs) (d : ℕ) :
    reflectionLegal (wholeWord p gs d) ∧
      (wholeWord p gs d).length=d*(gs.length+(PaidFilterSquare.checkSteps p).length) ∧
      (wholeWord p gs d).length ≤ d*(gs.length+30*p.nodes+1) ∧
      QueryCount (reflectionCompile (wholeWord p gs d))=0 ∧
      GateCount (reflectionCompile (wholeWord p gs d))=d*(gs.length+(PaidFilterSquare.checkSteps p).length) ∧
      reflectionProgramMatrix (wholeWord p gs d) ∈ Matrix.unitaryGroup (Reg (width p d)) ℂ ∧
      width p d=W+p.nodes+d := by
  have h : reflectionLegal (wholeWord p gs d) ∧
      (wholeWord p gs d).length=d*(gs.length+(PaidFilterSquare.checkSteps p).length) := by
    simpa only [wordFor,wholeWord,List.map_ofFn,Function.comp_def,List.length_ofFn] using
      wordFor_resources p gs hgs (List.ofFn (fun j : Fin d => j))
  have hb : (PaidFilterSquare.checkSteps p).length ≤ 30*p.nodes+1 :=
    (boolean_dag_resources p.graph p.output).2.1
  refine ⟨h.1,h.2,?_,queryCount_reflectionCompile _,?_,reflectionProgramMatrix_unitary _ h.1,rfl⟩
  · rw [h.2]
    simpa only [Nat.add_assoc] using Nat.mul_le_mul_left d (Nat.add_le_add_left hb gs.length)
  · rw [gateCount_reflectionCompile,h.2]

end QuantumAlgorithmResearch.RitzQuantumAccess.PaidFilterPower
