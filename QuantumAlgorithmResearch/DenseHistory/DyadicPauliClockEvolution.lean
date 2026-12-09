import QuantumAlgorithmResearch.DenseHistory.PredicatePauliPulseSequence
import QuantumAlgorithmResearch.DenseHistory.DyadicClockPulseFlow
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Actual finite coherent midpoint-clock evolution of the original rational
Pauli cut. Each pulse keeps its own rational time and uses source precision
s+1, including that producer's actual packet and kappa. Its additional
controller precision is computed from the rotation count of the actual
prefix body at that same source precision. The two controller bits are real
suffix wires outside the finite maximum of source/OAA work demands.

The input is an arbitrary joint data/two-clock vector in the proved common
initialization frame. Complete output bounds include every work and flag
coordinate. Later actual unitaries propagate all residuals; no approximate
workspace reset or commutation of actual words is assumed. The ideal clock
flow is the actual staticTime/primitiveTime function on raw LSB labels.

The literal inverse has the same complete-output bound toward the adjoint
ideal flow. Zero-time descriptors are retained, including q=0 and S=0/T=0.
An empty descriptor list has an empty word but still the declared two-bit
controller suffix. This is not a purifier, signal, AE, fixed-alphabet or
runtime certification.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.DyadicPauliClockEvolution

open Matrix TaylorFiniteInstructions FilteredEvolution
open DyadicClockPulses
open scoped Classical Matrix.Norms.L2Operator

/-- The count is read from the actual finite source word, never from a matrix. -/
def rotations (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (p : Pulse q) : ℕ :=
  FiniteKnownControlWhole.rotationCount (FinitePredicateControl.prefixBody (2*q)
    (PredicatePauliEvolution.sourceWord n R hRn p.time (s+1) h J))

def controlBits (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (p : Pulse q) : ℕ :=
  PauliFiniteControlledEvolution.controlPrecision (rotations n R hRn q s h J p) (s+1)

/-- The requested s is distinct from the actual base source precision s+1. -/
def compilePulse (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (p : Pulse q) : PredicatePauliPulseSequence.Pulse (2*q) :=
  ⟨p.time,s+1,controlBits n R hRn q s h J p,DyadicClockPulseFlow.guardOfControl p.control⟩

def compilePulses (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) : List (PredicatePauliPulseSequence.Pulse (2*q)) :=
  ps.map (compilePulse n R hRn q s h J)

theorem compilePulses_length (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    (compilePulses n R hRn q s h J ps).length=ps.length := by simp [compilePulses]

def commonWork (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) : ℕ :=
  PredicatePauliPulseSequence.commonWork n R hRn h J (compilePulses n R hRn q s h J ps)

def instructions (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) :
    List (Instruction (commonWork n R hRn q s h J ps+n+2*q+2)) :=
  PredicatePauliPulseSequence.instructions n R hRn h J (compilePulses n R hRn q s h J ps)

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) :
    List (Instruction (commonWork n R hRn q s h J ps+n+2*q+2)) :=
  wordAdjoint (instructions n R hRn q s h J ps)

noncomputable def initialFrame (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    Matrix (Reg (commonWork n R hRn q s h J ps+n+2*q+2)) (Reg n × Reg (2*q)) ℂ :=
  PredicatePauliSharedFrame.globalFrame (commonWork n R hRn q s h J ps) n (2*q)

theorem initialFrame_isometry (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (initialFrame n R hRn q s h J ps) :=
  PredicatePauliSharedFrame.globalFrame_isometry _ _ _

noncomputable def target (n R q : ℕ) (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  DyadicClockPulseFlow.orderedProduct (PauliSourceBudget.originalCut n R h J) ps

theorem target_activeTime (n R q : ℕ) (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    target n R q h J ps=DyadicClockPulseFlow.clockEvolution
      (PauliSourceBudget.originalCut n R h J)
      (fun z => (activeTime ps (DyadicClockPulseFlow.clockRead q z).1
        (DyadicClockPulseFlow.clockRead q z).2 : ℝ)) :=
  DyadicClockPulseFlow.orderedProduct_eq (PauliSourceBudget.originalCut n R h J) ps

def gateBudget (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) : ℕ :=
  PredicatePauliPulseSequence.gateBudget n R hRn h J (compilePulses n R hRn q s h J ps)

theorem gateBudget_cons (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (p : Pulse q) (ps : List (Pulse q)) :
    gateBudget n R hRn q s h J (p::ps)=
      31*(PredicatePauliEvolution.sourceWord n R hRn p.time (s+1) h J).length+
        2*(DyadicClockPulseFlow.guardOfControl p.control).computeCost+gateBudget n R hRn q s h J ps := rfl

private theorem successor_budget (s : ℕ) :
    1/(2:ℝ)^(s+1)+1/(2:ℝ)^(s+1+1) ≤ 1/(2:ℝ)^s := by
  have hp : (0:ℝ)<2^s := by positivity
  simp only [pow_succ]
  field_simp
  nlinarith

theorem itemError_le (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (p : Pulse q) :
    PredicatePauliPulseSequence.itemError n R hRn h J (compilePulse n R hRn q s h J p) ≤ 1/(2:ℝ)^s := by
  change 1/(2:ℝ)^(s+1)+4*(rotations n R hRn q s h J p:ℝ)/
    (2:ℝ)^(PauliFiniteControlledEvolution.controlPrecision
      (rotations n R hRn q s h J p) (s+1)) ≤ _
  exact (add_le_add le_rfl (PauliFiniteControlledEvolution.controlPrecision_budget
    (rotations n R hRn q s h J p) (s+1))).trans (successor_budget s)

theorem errorBudget_le (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    PredicatePauliPulseSequence.errorBudget n R hRn h J (compilePulses n R hRn q s h J ps) ≤
      (ps.length:ℝ)/(2:ℝ)^s := by
  induction ps with
  | nil => simp [compilePulses,PredicatePauliPulseSequence.errorBudget]
  | cons p ps ih =>
    change PredicatePauliPulseSequence.itemError n R hRn h J (compilePulse n R hRn q s h J p)+
      PredicatePauliPulseSequence.errorBudget n R hRn h J (compilePulses n R hRn q s h J ps) ≤ _
    calc
      _ ≤ 1/(2:ℝ)^s+(ps.length:ℝ)/(2:ℝ)^s :=
        add_le_add (itemError_le n R hRn q s h J p) ih
      _ = ((p::ps).length:ℝ)/(2:ℝ)^s := by
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        ring

/-- Both targets are built from the same original rational cut and pulse times. -/
theorem targetProduct_compile (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    PredicatePauliPulseSequence.targetProduct n R h J (compilePulses n R hRn q s h J ps)=target n R q h J ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change PredicatePauliPulseSequence.targetProduct n R h J (compilePulses n R hRn q s h J ps)*
      PredicatePauliEvolution.target n R p.time h J (DyadicClockPulseFlow.guardOfControl p.control)=
        target n R q h J ps*DyadicClockPulseFlow.pulseTarget (PauliSourceBudget.originalCut n R h J) p
    exact congrArg (fun A => A*DyadicClockPulseFlow.pulseTarget
      (PauliSourceBudget.originalCut n R h J) p) ih

/-- Complete coherent data/two-clock output, including all work and flag leakage. -/
theorem output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn q s h J ps)*ᵥ
          (initialFrame n R hRn q s h J ps*ᵥΨ)-
        initialFrame n R hRn q s h J ps*ᵥ(target n R q h J ps*ᵥΨ))‖ ≤
      ((ps.length:ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  have hh := PredicatePauliPulseSequence.output_error n R hRn h J (compilePulses n R hRn q s h J ps) Ψ
  rw [targetProduct_compile] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (errorBudget_le n R hRn q s h J ps) (norm_nonneg _))

theorem inverse_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn q s h J ps)*ᵥ
          (initialFrame n R hRn q s h J ps*ᵥΨ)-
        initialFrame n R hRn q s h J ps*ᵥ((target n R q h J ps)ᴴ*ᵥΨ))‖ ≤
      ((ps.length:ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  have hh := PredicatePauliPulseSequence.inverse_output_error n R hRn h J (compilePulses n R hRn q s h J ps) Ψ
  rw [targetProduct_compile] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (errorBudget_le n R hRn q s h J ps) (norm_nonneg _))

theorem resources (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) :
    reflectionLegal ((instructions n R hRn q s h J ps).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn q s h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn q s h J ps).map interpret)) ≤
        gateBudget n R hRn q s h J ps :=
  PredicatePauliPulseSequence.resources n R hRn h J (compilePulses n R hRn q s h J ps)

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) :
    reflectionLegal ((inverseInstructions n R hRn q s h J ps).map interpret) ∧
      (inverseInstructions n R hRn q s h J ps).length=(instructions n R hRn q s h J ps).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn q s h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn q s h J ps).map interpret)) ≤
        gateBudget n R hRn q s h J ps := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn q s h J ps).1
  · have hh := (resources n R hRn q s h J ps).2.2
    simpa only [gateCount_reflectionCompile,List.length_map,inverseInstructions,
      wordAdjoint_length] using hh

/-- Every target below uses the actual raw-bit clockLabel of the original clock API. -/
noncomputable def staticTarget (n R q : ℕ) (S : ℚ) (h J : ℕ → ℚ) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  DyadicClockPulseFlow.clockEvolution (PauliSourceBudget.originalCut n R h J)
    (fun z => Clock.staticTime (2^q) (S:ℝ) (Clock.clockLabel q (DyadicClockPulseFlow.clockRead q z).1))

noncomputable def primitiveTarget (n R q : ℕ) (S : ℚ) (h J : ℕ → ℚ) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  DyadicClockPulseFlow.clockEvolution (PauliSourceBudget.originalCut n R h J)
    (fun z => Clock.primitiveTime (2^q) (S:ℝ)
      (Clock.clockLabel q (DyadicClockPulseFlow.clockRead q z).1,Clock.clockLabel q (DyadicClockPulseFlow.clockRead q z).2))

noncomputable def shiftedTarget (n R q : ℕ) (S T : ℚ) (h J : ℕ → ℚ) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  DyadicClockPulseFlow.clockEvolution (PauliSourceBudget.originalCut n R h J)
    (fun z => (T:ℝ)+Clock.primitiveTime (2^q) (S:ℝ)
      (Clock.clockLabel q (DyadicClockPulseFlow.clockRead q z).1,Clock.clockLabel q (DyadicClockPulseFlow.clockRead q z).2))

theorem target_static (n R q : ℕ) (S : ℚ) (h J : ℕ → ℚ) :
    target n R q h J (staticPulses q S)=staticTarget n R q S h J :=
  DyadicClockPulseFlow.static_flow q (PauliSourceBudget.originalCut n R h J) S

theorem target_primitive (n R q : ℕ) (S : ℚ) (h J : ℕ → ℚ) :
    target n R q h J (primitivePulses q S)=primitiveTarget n R q S h J :=
  DyadicClockPulseFlow.primitive_flow q (PauliSourceBudget.originalCut n R h J) S

theorem target_shifted (n R q : ℕ) (S T : ℚ) (h J : ℕ → ℚ) :
    target n R q h J (shiftedPulses q S T)=shiftedTarget n R q S T h J :=
  DyadicClockPulseFlow.shifted_flow q (PauliSourceBudget.originalCut n R h J) S T

theorem static_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn q s h J (staticPulses q S))*ᵥ
          (initialFrame n R hRn q s h J (staticPulses q S)*ᵥΨ)-
        initialFrame n R hRn q s h J (staticPulses q S)*ᵥ(staticTarget n R q S h J*ᵥΨ))‖ ≤
      (((q+1:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_static,staticPulses_length] using
    output_error n R hRn q s h J (staticPulses q S) Ψ

theorem primitive_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn q s h J (primitivePulses q S))*ᵥ
          (initialFrame n R hRn q s h J (primitivePulses q S)*ᵥΨ)-
        initialFrame n R hRn q s h J (primitivePulses q S)*ᵥ(primitiveTarget n R q S h J*ᵥΨ))‖ ≤
      ((((q+1)^2:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_primitive,primitivePulses_length] using
    output_error n R hRn q s h J (primitivePulses q S) Ψ

theorem shifted_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S T : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (instructions n R hRn q s h J (shiftedPulses q S T))*ᵥ
          (initialFrame n R hRn q s h J (shiftedPulses q S T)*ᵥΨ)-
        initialFrame n R hRn q s h J (shiftedPulses q S T)*ᵥ(shiftedTarget n R q S T h J*ᵥΨ))‖ ≤
      ((((q+1)^2+1:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_shifted,shiftedPulses_length] using
    output_error n R hRn q s h J (shiftedPulses q S T) Ψ

theorem static_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn q s h J (staticPulses q S))*ᵥ
          (initialFrame n R hRn q s h J (staticPulses q S)*ᵥΨ)-
        initialFrame n R hRn q s h J (staticPulses q S)*ᵥ((staticTarget n R q S h J)ᴴ*ᵥΨ))‖ ≤
      (((q+1:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_static,staticPulses_length] using
    inverse_output_error n R hRn q s h J (staticPulses q S) Ψ

theorem primitive_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn q s h J (primitivePulses q S))*ᵥ
          (initialFrame n R hRn q s h J (primitivePulses q S)*ᵥΨ)-
        initialFrame n R hRn q s h J (primitivePulses q S)*ᵥ((primitiveTarget n R q S h J)ᴴ*ᵥΨ))‖ ≤
      ((((q+1)^2:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_primitive,primitivePulses_length] using
    inverse_output_error n R hRn q s h J (primitivePulses q S) Ψ

theorem shifted_inverse_output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (S T : ℚ)
    (h J : ℕ → ℚ) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (FiniteKnownControlWord.matrix (inverseInstructions n R hRn q s h J (shiftedPulses q S T))*ᵥ
          (initialFrame n R hRn q s h J (shiftedPulses q S T)*ᵥΨ)-
        initialFrame n R hRn q s h J (shiftedPulses q S T)*ᵥ((shiftedTarget n R q S T h J)ᴴ*ᵥΨ))‖ ≤
      ((((q+1)^2+1:ℕ):ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Ψ‖ := by
  simpa only [target_shifted,shiftedPulses_length] using
    inverse_output_error n R hRn q s h J (shiftedPulses q S T) Ψ

end QuantumAlgorithmResearch.DenseHistory.DyadicPauliClockEvolution
