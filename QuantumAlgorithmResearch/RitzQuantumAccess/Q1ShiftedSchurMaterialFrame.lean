import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurMaterialMean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellColumn
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! candidate. Material success-corner transport on the
WHOLE old physical register. Only the newly appended mean ancillas start
zero. Every old spectator is arbitrary. The entire comparison failure state
is retained by the actual mapped unitary; no clean whole-Run claim is made.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialFrame
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurMaterialThreshold.program

def extra {M m : ℕ} (p : BooleanDAGWord M m) : ℕ := p.nodes+(4*m+1)
def width {M m : ℕ} (S : ℕ) (p : BooleanDAGWord M m) : ℕ := S+extra p

def selected {M S : ℕ} (f : Fin M ↪ Fin S) (x : Reg S) : Reg M := fun i => x (f i)

/-- Shared old input wires; every remaining local mean wire is physically
appended. No old spectator is borrowed as comparison workspace. -/
def lift {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S) :
    Fin (q1ComputedMeanWires p) ↪ Fin (width S p) :=
  ⟨(fun i => if hi : i.val<M then
      ⟨(f ⟨i.val,hi⟩).val,by
        have := (f ⟨i.val,hi⟩).isLt
        unfold width
        omega⟩
    else ⟨S+(i.val-M),by
      have := i.isLt
      dsimp only [q1ComputedMeanWires] at this
      dsimp only [width,extra]
      omega⟩),by
    intro i j h
    apply Fin.ext
    have hv := congrArg (fun z : Fin (width S p) => z.val) h
    by_cases hi : i.val<M
    · by_cases hj : j.val<M
      · simp only [dif_pos hi,dif_pos hj] at hv
        have he : (f ⟨i.val,hi⟩)=(f ⟨j.val,hj⟩) := Fin.ext hv
        exact congrArg (fun z : Fin M => z.val) (f.injective he)
      · simp only [dif_pos hi,dif_neg hj] at hv
        have := (f ⟨i.val,hi⟩).isLt
        omega
    · by_cases hj : j.val<M
      · simp only [dif_neg hi,dif_pos hj] at hv
        have := (f ⟨j.val,hj⟩).isLt
        omega
      · simp only [dif_neg hi,dif_neg hj] at hv
        omega⟩

def pad {M m : ℕ} (S : ℕ) (p : BooleanDAGWord M m) (x : Reg S) : Reg (width S p) :=
  fun j => if hj : j.val<S then x ⟨j.val,hj⟩ else false

noncomputable def frame {M m : ℕ} (S : ℕ) (p : BooleanDAGWord M m) :
    Matrix (Reg (width S p)) (Reg S) ℂ := fun z x => if z=pad S p x then 1 else 0

noncomputable def mappedSteps {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S) :
    List (ReflectionGate (width S p)) :=
  (q1ComputedMeanSteps p).map (knownWireGateMap (lift p f))

private theorem pad_read {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (x : Reg S) (i : Fin (q1ComputedMeanWires p)) :
    pad S p x (lift p f i)=q1ComputedMeanInput p (selected f x) i := by
  by_cases hi : i.val<M
  · simp only [lift,Function.Embedding.coeFn_mk,dif_pos hi,pad,
      dif_pos (f ⟨i.val,hi⟩).isLt,q1ComputedMeanInput,selected]
  · have hs : ¬S+(i.val-M)<S := by omega
    simp only [lift,Function.Embedding.coeFn_mk,dif_neg hi,pad,dif_neg hs,
      q1ComputedMeanInput]

private theorem outside_old {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (j : Fin (width S p)) (hout : ¬∃ i, lift p f i=j) :
    ∃ hj : j.val<S, ¬∃ i, f i=(⟨j.val,hj⟩ : Fin S) := by
  have hj : j.val<S := by
    by_contra hn
    have hival : M+(j.val-S)<q1ComputedMeanWires p := by
      have := j.isLt
      dsimp only [width,extra] at this
      dsimp only [q1ComputedMeanWires]
      omega
    let i : Fin (q1ComputedMeanWires p) := ⟨M+(j.val-S),hival⟩
    have hi : ¬i.val<M := by dsimp only [i]; omega
    have he : lift p f i=j := by
      apply Fin.ext
      simp only [lift,Function.Embedding.coeFn_mk,dif_neg hi]
      dsimp only [i]
      omega
    exact hout ⟨i,he⟩
  refine ⟨hj,?_⟩
  rintro ⟨i,hi⟩
  have hil : i.val<q1ComputedMeanWires p := by
    have := i.isLt
    dsimp only [q1ComputedMeanWires]
    omega
  have he : lift p f ⟨i.val,hil⟩=j := by
    apply Fin.ext
    simpa only [lift,Function.Embedding.coeFn_mk,dif_pos i.isLt] using
      congrArg (fun z : Fin S => z.val) hi
  exact hout ⟨⟨i.val,hil⟩,he⟩

private theorem old_outside {M m S : ℕ} (p : BooleanDAGWord M m) (f : Fin M ↪ Fin S)
    (j : Fin S) (hout : ¬∃ i, f i=j) :
    ¬∃ i, lift p f i=(⟨j.val,by
      have := j.isLt
      dsimp only [width]
      omega⟩ : Fin (width S p)) := by
  rintro ⟨i,hi⟩
  have hv := congrArg (fun z : Fin (width S p) => z.val) hi
  by_cases him : i.val<M
  · have he : f ⟨i.val,him⟩=j := by
      apply Fin.ext
      simpa only [lift,Function.Embedding.coeFn_mk,dif_pos him] using hv
    exact hout ⟨⟨i.val,him⟩,he⟩
  · have := j.isLt
    simp only [lift,Function.Embedding.coeFn_mk,dif_neg him] at hv
    omega

/-- Equal outside backgrounds suffice; their shared selected inputs may be
different. This is a representation identity, not a preparation operation. -/
private theorem replace_input {M m S : ℕ} (p : BooleanDAGWord M m)
    (f : Fin M ↪ Fin S) (x y : Reg S)
    (hbg : ∀ j : Fin S, (¬∃ i, f i=j) → x j=y j) :
    wireContextExtend (lift p f) (pad S p x)
      (q1ComputedMeanInput p (selected f y))=pad S p y := by
  funext j
  by_cases hj : ∃ i, lift p f i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [(wire_context_extend _ _ _ _).1]
    exact (pad_read p f y i).symm
  · rw [(wire_context_extend _ _ _ _).2.1 _ _ hj]
    obtain ⟨hjS,hout⟩ := outside_old p f j hj
    simp only [pad,dif_pos hjS]
    exact hbg ⟨j.val,hjS⟩ hout

private theorem local_corner {M m : ℕ} (p : BooleanDAGWord M m) (x y : Reg M) :
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p x))
      (Run 1 (reflectionCompile (q1ComputedMeanSteps p)) (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p y))) =
      if x=y then (q1ComparisonValue m (q1ComputedMeanWord p x):ℂ) else 0 := by
  have hc := congrFun (congrFun (q1_computed_mean_corner M m p) x) y
  rw [Matrix.mul_assoc] at hc
  rw [run_reflectionCompile]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,q1ComputedMeanFrame,
    Qatlib.Foundations.PureStateMath.Inner,ApplyGate,Matrix.mulVec,dotProduct,Pi.star_apply,
    Qatlib.Foundations.PureStateMath.Ket,Matrix.diagonal_apply] using hc

/-- Successful whole-old-register corner of the ACTUAL mapped mean word.
Old spectator bits are arbitrary. No assertion is made that a comparison
failure returns its mean workspace to zero. -/
theorem whole_register_corner {M m S : ℕ} (p : BooleanDAGWord M m)
    (f : Fin M ↪ Fin S) :
    (frame S p)ᴴ * reflectionProgramMatrix (mappedSteps p f) * frame S p =
      Matrix.diagonal (fun x : Reg S =>
        (q1ComparisonValue m (q1ComputedMeanWord p (selected f x)):ℂ)) := by
  classical
  have hl := (q1_computed_mean_resources M m p).1
  have hemb (x : Reg S) :
      wireContextEmbed (lift p f) (pad S p x) (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f x))) =
        Qatlib.Foundations.PureStateMath.Ket (pad S p x) := by
    rw [wire_context_ket,replace_input p f x x (fun _ _ => rfl)]
  ext x y
  rw [Matrix.mul_assoc]
  change Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (pad S p x))
    (ApplyGate (reflectionProgramMatrix (mappedSteps p f)) (Qatlib.Foundations.PureStateMath.Ket (pad S p y))) = _
  rw [← run_reflectionCompile]
  by_cases hbg : ∀ j : Fin S, (¬∃ i, f i=j) → x j=y j
  · have hey : wireContextEmbed (lift p f) (pad S p x)
        (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f y)))=Qatlib.Foundations.PureStateMath.Ket (pad S p y) := by
      rw [wire_context_ket,replace_input p f x y hbg]
    rw [← hemb x,← hey]
    change Qatlib.Foundations.PureStateMath.Inner (wireContextEmbed (lift p f) (pad S p x)
      (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f x))))
      (Run 1 (reflectionCompile ((q1ComputedMeanSteps p).map (knownWireGateMap (lift p f))))
        (wireContextEmbed (lift p f) (pad S p x)
          (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f y))))) = _
    rw [wire_context_program _ _ _ _ _ hl,wire_context_inner,local_corner]
    have heq : selected f x=selected f y ↔ x=y := by
      constructor
      · intro hs
        funext j
        by_cases hj : ∃ i, f i=j
        · obtain ⟨i,rfl⟩ := hj
          exact congrFun hs i
        · exact hbg j hj
      · exact congrArg (selected f)
    simp only [Matrix.diagonal_apply,heq]
  · obtain ⟨j,hj,hxy⟩ : ∃ j : Fin S, (¬∃ i, f i=j) ∧ x j≠y j := by
      by_contra hn
      apply hbg
      intro j hj
      by_contra hne
      exact hn ⟨j,hj,hne⟩
    have hjL : j.val<width S p := by have := j.isLt; dsimp only [width]; omega
    let jL : Fin (width S p) := ⟨j.val,hjL⟩
    have hdiff : pad S p x jL≠pad S p y jL := by
      simpa only [pad,jL,dif_pos j.isLt] using hxy
    have hne : x≠y := by intro h; exact hxy (congrFun h j)
    rw [← hemb x,← hemb y]
    change Qatlib.Foundations.PureStateMath.Inner (wireContextEmbed (lift p f) (pad S p x)
      (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f x))))
      (Run 1 (reflectionCompile ((q1ComputedMeanSteps p).map (knownWireGateMap (lift p f))))
        (wireContextEmbed (lift p f) (pad S p y)
          (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (selected f y))))) = _
    rw [wire_context_program _ _ _ _ _ hl,
      wire_context_orthogonal _ _ _ _ _ jL (old_outside p f j hj) hdiff]
    simp only [Matrix.diagonal_apply,if_neg hne]

theorem whole_register_resources {M m S : ℕ} (p : BooleanDAGWord M m)
    (f : Fin M ↪ Fin S) :
    reflectionLegal (mappedSteps p f) ∧
      (mappedSteps p f).length=(q1ComputedMeanSteps p).length ∧
      QueryCount (reflectionCompile (mappedSteps p f))=0 ∧
      GateCount (reflectionCompile (mappedSteps p f))=(q1ComputedMeanSteps p).length ∧
      reflectionProgramMatrix (mappedSteps p f) ∈ Matrix.unitaryGroup (Reg (width S p)) ℂ := by
  have hl : reflectionLegal (mappedSteps p f) :=
    knownWireMapList_legal _ _ (q1_computed_mean_resources M m p).1
  have hlen : (mappedSteps p f).length=(q1ComputedMeanSteps p).length := by
    simp only [mappedSteps,List.length_map]
  exact ⟨hl,hlen,queryCount_reflectionCompile _,
    (gateCount_reflectionCompile _).trans hlen,reflectionProgramMatrix_unitary _ hl⟩

/-- Actual physical low-n cell wires and the two nonadjacent row-tag wires.
The n+1st literal frequency-padding bit is an OLD spectator, not an ancilla. -/
def actualInputs (n qw b qe s : ℕ) :
    Fin (ShiftedSchurMaterialThreshold.inputWidth n) ↪
      Fin (ShiftedSchurCellFourier.width n qw b qe s) :=
  let A := ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s
  ⟨(fun i => if hi : i.val<n then ⟨i.val,by
      have := ShiftedSchurPhaseContext.le_actualSourceWidth n qw b qe s
      change i.val<A+2+n
      omega⟩
    else if i.val=n then ⟨A,by change A<A+2+n; omega⟩
    else ⟨A+1,by change A+1<A+2+n; omega⟩),by
    intro i j h
    apply Fin.ext
    have hnA := ShiftedSchurPhaseContext.le_actualSourceWidth n qw b qe s
    have hi := i.isLt
    have hj := j.isLt
    unfold ShiftedSchurMaterialThreshold.inputWidth at hi hj
    have hv := congrArg (fun z : Fin (ShiftedSchurCellFourier.width n qw b qe s) => z.val) h
    simp only [apply_dite,apply_ite] at hv
    split_ifs at hv <;> omega⟩

theorem actual_selected_input (n qw b qe s : ℕ)
    (x : Reg (ShiftedSchurCellFourier.width n qw b qe s)) :
    selected (actualInputs n qw b qe s) x =
      ShiftedSchurMaterialThreshold.input n
        (fun i => x (ShiftedSchurCellFourier.cellWires n qw b qe s i))
        (x ⟨ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s,by
          change ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s <
            ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+2+n
          omega⟩)
        (x ⟨ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+1,by
          change ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+1 <
            ShiftedSchurPhaseContext.actualSourceWidth n qw b qe s+2+n
          omega⟩) := by
  funext i
  dsimp only [selected,actualInputs,ShiftedSchurMaterialThreshold.input,
    ShiftedSchurCellFourier.cellWires,Function.Embedding.coeFn_mk]
  split_ifs <;> rfl

/-- Physical material mean on the complete actual old CellColumn layout.
Every old l/e, padding, graph, output and phase scratch bit is arbitrary. -/
theorem actual_corner (n qw b qe s J q : ℕ) (ell a c sigma : ℚ) (H : ℕ)
    (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma) (hc : ell ≤ c ∧ c ≤ sigma)
    (hH : 2*sigma/ell ≤ (H:ℚ)) :
    let S := ShiftedSchurCellFourier.width n qw b qe s
    let p := ShiftedSchurMaterialThreshold.program n J q a c sigma (H:ℚ)
    let f := actualInputs n qw b qe s
    (frame S p)ᴴ * reflectionProgramMatrix (mappedSteps p f) * frame S p =
      Matrix.diagonal (fun x : Reg S =>
        (ShiftedSchurMaterialMean.value n J q a c sigma H (selected f x):ℂ)) := by
  dsimp only
  rw [whole_register_corner]
  congr 1
  funext x
  exact congrArg (fun r : ℝ => (r:ℂ))
    (ShiftedSchurMaterialMean.produced_mean n J q ell a c sigma H hell ha hc hH
      (selected (actualInputs n qw b qe s) x))

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialFrame
