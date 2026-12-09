import QuantumAlgorithmResearch.DenseHistory.PredicatePauliSharedFrame
import QuantumAlgorithmResearch.DenseHistory.ClockNativeDiscrete
import QuantumAlgorithmResearch.DenseHistory.ClockThresholdBudget
import Qatlib.Foundations.PureStateMath.Tensor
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
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
The actual discrete clock coefficient word in the shared Pauli layout.
Its raw q bits are the first q passive clock bits; every arithmetic,
comparison and dummy auxiliary has its own appended register. No shared
Pauli work, predicate flag or controller AND wire is borrowed.

The proved identity is the compressed corner on the actual extended frame.
It is not a strong W F = F D law: the coefficient auxiliaries can leave
their zero sector. Cross-column matrix entries are handled by the actual
context program and arbitrary-background orthogonality, not by assuming
spectator success or resetting an auxiliary. The actual clipped weights
are retained, including the physical minus phase at threshold width zero.

All constructors inspect finite indices and the existing finite arithmetic
graph. No clock labels are enumerated. No E-adjoint/O/E signal, state
preparation, purifier or AE construction is supplied here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.ClockCoefficientSharedFrame

open Matrix TaylorFiniteInstructions
open TaylorInstructionEmbedding FiniteKnownControlWord
open QuantumAlgorithmResearch.RitzQuantumAccess
open FilteredEvolution.Clock
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev baseWidth (P n q : ℕ) : ℕ := P+n+2*q+2
def auxWidth {q bw : ℕ} (p : BooleanDAGWord q bw) : ℕ := q1ComputedMeanAuxWires p

/-- Actual physical first-clock addresses in the 2q passive register. -/
def firstWire {q : ℕ} (i : Fin q) : Fin (2*q) := ⟨i.val,by have := i.isLt; omega⟩
def firstClock (q : ℕ) (z : Reg (2*q)) : Reg q := fun i => z (firstWire i)

/-- Raw q1 input goes to the first clock; all q1 aux goes to its own suffix. -/
def placement (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    Fin (q1ComputedMeanWires p) ↪ Fin (baseWidth P n q+auxWidth p) where
  toFun i := if hi : i.val < q then
      ⟨P+n+i.val,by dsimp [baseWidth]; have := i.isLt; omega⟩
    else ⟨baseWidth P n q+(i.val-q),by
      have := i.isLt
      dsimp [baseWidth,auxWidth,q1ComputedMeanAuxWires,q1ComputedMeanWires] at *
      omega⟩
  inj' := by
    intro i j hij
    have hv := congrArg Fin.val hij
    have hi := i.isLt
    have hj := j.isLt
    by_cases hqi : i.val < q <;> by_cases hqj : j.val < q <;>
      simp [hqi,hqj,baseWidth] at hv <;> apply Fin.ext <;> omega

def instructions (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    List (Instruction (baseWidth P n q+auxWidth p)) :=
  renameWord (placement P n p) (ClockNativeDiscrete.meanInstructions p)

private theorem local_legal {q bw : ℕ} (p : BooleanDAGWord q bw) :
    reflectionLegal ((ClockNativeDiscrete.meanInstructions p).map interpret) :=
  ClockNativeDiscrete.expandWord_legal _ (ClockNativeInstructions.meanInstructions_legal p)

theorem length_eq (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    (instructions P n p).length=
      2*(booleanDAGSteps p.graph p.output).length+16*bw^2+34*bw+10 := by
  rw [instructions,renameWord_length,ClockNativeDiscrete.mean_length]

theorem resources (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    reflectionLegal ((instructions P n p).map interpret) ∧
      QueryCount (reflectionCompile ((instructions P n p).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions P n p).map interpret))=
        2*(booleanDAGSteps p.graph p.output).length+16*bw^2+34*bw+10 := by
  refine ⟨renameWord_legal _ _ (local_legal p),queryCount_reflectionCompile _,?_⟩
  rw [gateCount_reflectionCompile,List.length_map,length_eq]

theorem unitary (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    matrix (instructions P n p) ∈ Matrix.unitaryGroup (Reg (baseWidth P n q+auxWidth p)) ℂ :=
  reflectionProgramMatrix_unitary _ (resources P n p).1

private theorem local_matrix {q bw : ℕ} (p : BooleanDAGWord q bw) :
    matrix (ClockNativeDiscrete.meanInstructions p)=reflectionProgramMatrix (q1ComputedMeanSteps p) :=
  (ClockNativeDiscrete.expandWord_matrix (ClockNativeInstructions.meanInstructions p)).trans
    (ClockNativeInstructions.meanInstructions_matrix p)

/-- The very same actual q1 clean-input corner, without a supplied action law. -/
private theorem local_corner {q bw : ℕ} (p : BooleanDAGWord q bw) (x y : Reg q) :
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p x))
      (matrix (ClockNativeDiscrete.meanInstructions p)*ᵥQatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p y))=
      Matrix.diagonal (fun z : Reg q => (q1ComparisonValue bw (q1ComputedMeanWord p z) : ℂ)) x y := by
  rw [local_matrix]
  simpa [Qatlib.Foundations.PureStateMath.Inner,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using q1_computed_mean_raw_corner_entry p x y

/-- The actual global frame with the independent q1 auxiliaries appended zero. -/
noncomputable def frame (P n q A : ℕ) :
    Matrix (Reg (baseWidth P n q+A)) (Reg n × Reg (2*q)) ℂ :=
  TaylorQueryPrefixLift.cleanFrame (baseWidth P n q) A *
    PredicatePauliSharedFrame.globalFrame P n (2*q)

def point (P n q A : ℕ) (u : Reg n × Reg (2*q)) : Reg (baseWidth P n q+A) :=
  (regAppendEquiv (baseWidth P n q) A).symm
    (PredicatePauliSharedFrame.globalPoint P n (2*q) u.1 u.2,ZeroStr A)

private theorem append_clean_ket (N A : ℕ) (x : Reg N) :
    TaylorQueryPrefixLift.cleanFrame N A *ᵥ Qatlib.Foundations.PureStateMath.Ket x=
      Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv N A).symm (x,ZeroStr A)) := by
  funext y
  simp [TaylorQueryPrefixLift.cleanFrame,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem frame_ket (P n q A : ℕ) (u : Reg n × Reg (2*q)) :
    frame P n q A *ᵥ Qatlib.Foundations.PureStateMath.Ket u=Qatlib.Foundations.PureStateMath.Ket (point P n q A u) := by
  rw [frame,← Matrix.mulVec_mulVec,PredicatePauliSharedFrame.globalFrame_ket P n (2*q) u]
  exact append_clean_ket _ _ _

theorem frame_isometry (P n q A : ℕ) : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (frame P n q A) :=
  Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (TaylorQueryPrefixLift.cleanFrame_isometry _ _)
    (PredicatePauliSharedFrame.globalFrame_isometry _ _ _)

theorem point_prefix (P n q A : ℕ) (u : Reg n × Reg (2*q)) (i : Fin (baseWidth P n q)) :
    point P n q A u (Fin.castAdd A i)=
      PredicatePauliSharedFrame.globalPoint P n (2*q) u.1 u.2 i := by
  change (regAppendEquiv (baseWidth P n q) A (point P n q A u)).1 i=_
  rw [point,Equiv.apply_symm_apply]

theorem point_aux (P n q A : ℕ) (u : Reg n × Reg (2*q)) (i : Fin A) :
    point P n q A u (Fin.natAdd (baseWidth P n q) i)=false := by
  change (regAppendEquiv (baseWidth P n q) A (point P n q A u)).2 i=false
  simp only [point,Equiv.apply_symm_apply,ZeroStr]

theorem point_clock (P n q A : ℕ) (u : Reg n × Reg (2*q)) (j : Fin (2*q)) :
    point P n q A u
      (Fin.castAdd A (Fin.castAdd 2 (Fin.natAdd (P+n) j)))=u.2 j := by
  rw [point_prefix,PredicatePauliSharedFrame.globalPoint_clock]

theorem point_injective (P n q A : ℕ) : Function.Injective (point P n q A) := by
  intro u v he
  apply Prod.ext
  · funext i
    have hh := congrFun he (Fin.castAdd A
      (Fin.castAdd 2 (Fin.castAdd (2*q) (PauliFiniteZeroFrame.dataEmbedding P n 0 i))))
    simpa only [point_prefix,PredicatePauliSharedFrame.globalPoint_data] using hh
  · funext j
    have hh := congrFun he (Fin.castAdd A (Fin.castAdd 2 (Fin.natAdd (P+n) j)))
    simpa only [point_clock] using hh

/-- Restriction of every physical frame point to the real coefficient wires. -/
theorem point_read (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw)
    (u : Reg n × Reg (2*q)) (i : Fin (q1ComputedMeanWires p)) :
    point P n q (auxWidth p) u (placement P n p i)=
      q1ComputedMeanInput p (firstClock q u.2) i := by
  by_cases hi : i.val < q
  · let j : Fin q := ⟨i.val,hi⟩
    have he : placement P n p i=Fin.castAdd (auxWidth p)
        (Fin.castAdd 2 (Fin.natAdd (P+n) (firstWire j))) := by
      apply Fin.ext
      simp [placement,hi,firstWire,j]
    rw [he]
    erw [point_clock]
    simp only [q1ComputedMeanInput,dif_pos hi,firstClock]
    rfl
  · let j : Fin (auxWidth p) := ⟨i.val-q,by
      have := i.isLt
      dsimp [auxWidth,q1ComputedMeanAuxWires,q1ComputedMeanWires] at *
      omega⟩
    have he : placement P n p i=Fin.natAdd (baseWidth P n q) j := by
      apply Fin.ext
      simp [placement,hi,j]
    rw [he,point_aux]
    simp [q1ComputedMeanInput,hi]

theorem point_self (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw)
    (u : Reg n × Reg (2*q)) :
    wireContextExtend (placement P n p) (point P n q (auxWidth p) u)
      (q1ComputedMeanInput p (firstClock q u.2))=point P n q (auxWidth p) u := by
  funext r
  by_cases hr : ∃ i,placement P n p i=r
  · obtain ⟨i,rfl⟩ := hr
    rw [(wire_context_extend _ _ (placement P n p) _).1,point_read]
  · exact (wire_context_extend _ _ (placement P n p) _).2.1 _ r hr

private theorem outside_witness (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw)
    (u v : Reg n × Reg (2*q))
    (hne : point P n q (auxWidth p) u ≠
      wireContextExtend (placement P n p) (point P n q (auxWidth p) v)
        (q1ComputedMeanInput p (firstClock q u.2))) :
    ∃ r, (¬∃ i,placement P n p i=r) ∧
      point P n q (auxWidth p) u r ≠ point P n q (auxWidth p) v r := by
  by_contra hn
  push Not at hn
  apply hne
  funext r
  by_cases hr : ∃ i,placement P n p i=r
  · obtain ⟨i,rfl⟩ := hr
    rw [point_read,(wire_context_extend _ _ (placement P n p) _).1]
  · rw [(wire_context_extend _ _ (placement P n p) _).2.1 _ r hr]
    exact hn r (fun i hi => hr ⟨i,hi⟩)

private theorem run_point (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw)
    (u : Reg n × Reg (2*q)) :
    matrix (instructions P n p)*ᵥQatlib.Foundations.PureStateMath.Ket (point P n q (auxWidth p) u)=
      wireContextEmbed (placement P n p) (point P n q (auxWidth p) u)
        (matrix (ClockNativeDiscrete.meanInstructions p)*ᵥ
          Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (firstClock q u.2))) := by
  have hh := context_program (placement P n p) (point P n q (auxWidth p) u)
    (ClockNativeDiscrete.meanInstructions p) (local_legal p)
    (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (firstClock q u.2)))
  rw [wire_context_ket,point_self,run_reflectionCompile,run_reflectionCompile] at hh
  exact hh

private theorem corner_basis (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw)
    (u v : Reg n × Reg (2*q)) :
    Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket (point P n q (auxWidth p) u))
      (matrix (instructions P n p)*ᵥQatlib.Foundations.PureStateMath.Ket (point P n q (auxWidth p) v))=
      Matrix.diagonal (fun t : Reg n × Reg (2*q) =>
        (q1ComparisonValue bw (q1ComputedMeanWord p (firstClock q t.2)) : ℂ)) u v := by
  rw [run_point]
  by_cases he : point P n q (auxWidth p) u=
      wireContextExtend (placement P n p) (point P n q (auxWidth p) v)
        (q1ComputedMeanInput p (firstClock q u.2))
  · rw [he,← wire_context_ket,wire_context_inner,local_corner]
    by_cases huv : u=v
    · subst v
      simp
    · have hl : firstClock q u.2 ≠ firstClock q v.2 := by
        intro hh
        apply huv
        apply point_injective P n q (auxWidth p)
        exact he.trans (by rw [hh,point_self])
      simp [huv,hl]
  · obtain ⟨r,hr,hd⟩ := outside_witness P n p u v he
    have hs : Qatlib.Foundations.PureStateMath.Ket (point P n q (auxWidth p) u)=
        wireContextEmbed (placement P n p) (point P n q (auxWidth p) u)
          (Qatlib.Foundations.PureStateMath.Ket (q1ComputedMeanInput p (firstClock q u.2))) := by
      rw [wire_context_ket,point_self]
    rw [hs,wire_context_orthogonal _ _ _ _ _ r hr hd]
    have huv : u≠v := by
      intro hh
      subst v
      exact he (point_self P n p u).symm
    simp [huv]

/-- Exact compressed corner only; no strong invariant-frame claim is made. -/
theorem corner_diagonal (P n : ℕ) {q bw : ℕ} (p : BooleanDAGWord q bw) :
    (frame P n q (auxWidth p))ᴴ * matrix (instructions P n p) * frame P n q (auxWidth p)=
      Matrix.diagonal (fun t : Reg n × Reg (2*q) =>
        (q1ComparisonValue bw (q1ComputedMeanWord p (firstClock q t.2)) : ℂ)) := by
  have hf (u : Reg n × Reg (2*q)) :
      (fun x => frame P n q (auxWidth p) x u)=Qatlib.Foundations.PureStateMath.Ket (point P n q (auxWidth p) u) := by
    have hh := frame_ket P n q (auxWidth p) u
    funext x
    simpa [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using congrFun hh x
  ext u v
  rw [Matrix.mul_assoc]
  change Qatlib.Foundations.PureStateMath.Inner (fun x => frame P n q (auxWidth p) x u)
    (ApplyGate (matrix (instructions P n p)) (fun x => frame P n q (auxWidth p) x v))=_
  rw [hf,hf]
  exact corner_basis P n p u v

def clockInstructions (P n q m d bw : ℕ) (primitive : Bool) :
    List (Instruction (baseWidth P n q+auxWidth (clockWeightProgram q m d bw primitive))) :=
  instructions P n (clockWeightProgram q m d bw primitive)

/-- Actual first-clock weight tensor data identity, on the real shared frame.
Odd d is unnecessary for this exact actual-weight corner; the separate
ideal rational-weight approximation theorem carries that hypothesis. -/
theorem clock_corner (P n q m d bw : ℕ) (primitive : Bool) :
    let p := clockWeightProgram q m d bw primitive
    (frame P n q (auxWidth p))ᴴ * matrix (clockInstructions P n q m d bw primitive) *
        frame P n q (auxWidth p)=
      TensorGate (1 : Matrix (Reg n) (Reg n) ℂ)
        (Matrix.diagonal (fun z : Reg (2*q) =>
          (thresholdActualWeight q m d bw primitive (firstClock q z) : ℂ))) := by
  dsimp only
  rw [clockInstructions,corner_diagonal]
  ext ⟨du,zu⟩ ⟨dv,zv⟩
  by_cases hd : du=dv <;> by_cases hz : zu=zv <;>
    simp [TensorGate,Prod.mk.injEq,hd,hz,thresholdActualWeight]

end QuantumAlgorithmResearch.DenseHistory.ClockCoefficientSharedFrame
