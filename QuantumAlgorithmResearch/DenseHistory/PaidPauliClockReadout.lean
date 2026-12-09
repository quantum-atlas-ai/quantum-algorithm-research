import QuantumAlgorithmResearch.DenseHistory.PauliClockWeightedSignal
import QuantumAlgorithmResearch.DenseHistory.PaidClockPurifierPreparation
import QuantumAlgorithmResearch.DenseHistory.ClockPaidReadout
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.OperatorErrors.OperatorError
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
Physical signed Born readout of the actual clipped weighted Pauli clock
signal, with a paid supplied finite preparation word on data and purifier.
The physical input is the complete zero seed, including all old work and
the two new Hadamard-controller bits. No postselection occurs.

Only a compressed operator estimate is extended to the purifier. The exact
environment compression identity is derived from the actual prefix matrix
and the real rectangular environment frame. Its Kronecker norm estimate
has no dimension loss. A full-output approximation for the coefficient
word is neither assumed nor inferred from its corner.

The target state is precisely the state produced by the supplied word,
with the actually paid 2q clock Hadamards. No arbitrary density operator or
purification existence theorem supplies a preparation. The final bound
adds the actual outer-controller signed-event error. Unclipped weights,
trace transport, Bohr-gap/locality budgets and AE are outside this module.
Validation is recorded with the source PR.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidPauliClockReadout

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord DyadicClockPulses
open scoped Classical Kronecker Matrix.Norms.L2Operator

def pool (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ) (ps : List (Pulse q)) : ℕ :=
  DyadicPauliClockEvolution.commonWork n R hRn q s h J ps

def signalWidth (n R : ℕ) (hRn : R ≤ n) (q s m d bw : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : ℕ :=
  PaidClockPurifierPreparation.oldWidth (pool n R hRn q s h J ps) n q
    (PauliClockWeightedSignal.auxiliaryWidth q m d bw primitive)

def totalWidth (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) : ℕ :=
  signalWidth n R hRn q s m d bw h J ps primitive+e

def preparation (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    List (Instruction (totalWidth n R hRn q s m d bw e h J ps primitive)) :=
  PaidClockPurifierPreparation.prepare (n:=n) (e:=e) (pool n R hRn q s h J ps) q
    (PauliClockWeightedSignal.auxiliaryWidth q m d bw primitive) Pprep

def signal (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    List (Instruction (totalWidth n R hRn q s m d bw e h J ps primitive)) :=
  TaylorPrefixLift.prefixWord e (PauliClockWeightedSignal.instructions n R hRn q s m d bw h J ps primitive)

def instructions (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    List (Instruction (totalWidth n R hRn q s m d bw e h J ps primitive+2)) :=
  PaidKnownHadamard.instructions (preparation n R hRn q s m d bw e h J ps primitive Pprep)
    (signal n R hRn q s m d bw e h J ps primitive) br

noncomputable def environmentFrame (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    Matrix (Reg (totalWidth n R hRn q s m d bw e h J ps primitive))
      ((Reg n × Reg (2*q)) × Reg e) ℂ :=
  PaidClockPurifierPreparation.fenv (pool n R hRn q s h J ps) n q
    (PauliClockWeightedSignal.auxiliaryWidth q m d bw primitive) e

noncomputable def environmentTarget (n R q m d bw e : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (primitive : Bool) :
    Matrix ((Reg n × Reg (2*q)) × Reg e) ((Reg n × Reg (2*q)) × Reg e) ℂ :=
  TensorGate (PauliClockWeightedSignal.target n R q m d bw h J ps primitive)
    (1 : Matrix (Reg e) (Reg e) ℂ)

noncomputable def targetMean (n R q m d bw e : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (primitive : Bool) (Pprep : List (Instruction (n+e))) : ℝ :=
  (Qatlib.Foundations.PureStateMath.Inner (PaidClockPurifierPreparation.logicalState (n:=n) (e:=e) q Pprep)
    (environmentTarget n R q m d bw e h J ps primitive*ᵥ
      PaidClockPurifierPreparation.logicalState (n:=n) (e:=e) q Pprep)).re

theorem signal_legal (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    reflectionLegal ((signal n R hRn q s m d bw e h J ps primitive).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources e _
    (PauliClockWeightedSignal.resources n R hRn q s m d bw h J ps primitive).1).1

theorem preparation_legal (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((preparation n R hRn q s m d bw e h J ps primitive Pprep).map interpret) :=
  PaidClockPurifierPreparation.prepare_legal (n:=n) (e:=e) _ _ _ Pprep hP

theorem signal_matrix (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    matrix (signal n R hRn q s m d bw e h J ps primitive)=
      relabelGate (regAppendEquiv (signalWidth n R hRn q s m d bw h J ps primitive) e).symm
        (TensorGate (matrix (PauliClockWeightedSignal.instructions n R hRn q s m d bw h J ps primitive))
          (1 : Matrix (Reg e) (Reg e) ℂ)) :=
  TaylorPrefixLift.prefixWord_matrix e _
    (PauliClockWeightedSignal.resources n R hRn q s m d bw h J ps primitive).1

private theorem compression_form {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (F : Matrix O I ℂ) (C : Matrix O O ℂ) (ψ φ : Qatlib.Foundations.PureStateMath.QState I) :
    Qatlib.Foundations.PureStateMath.Inner (F*ᵥψ) (C*ᵥ(F*ᵥφ))=Qatlib.Foundations.PureStateMath.Inner ψ ((Fᴴ*C*F)*ᵥφ) := by
  rw [inner_mulVec_left_rect]
  simp only [← Matrix.mulVec_mulVec]

private theorem row_compression {O P I : Type*} [Fintype O] [DecidableEq O]
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    (e : O ≃ P) (F : Matrix O I ℂ) (C : Matrix O O ℂ) :
    (PauliFiniteEnvironmentEvolution.rowRelabel e F)ᴴ*relabelGate e C*
        PauliFiniteEnvironmentEvolution.rowRelabel e F=Fᴴ*C*F := by
  ext i j
  have hh : Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket i)
      (((PauliFiniteEnvironmentEvolution.rowRelabel e F)ᴴ*relabelGate e C*
        PauliFiniteEnvironmentEvolution.rowRelabel e F)*ᵥQatlib.Foundations.PureStateMath.Ket j)=
      Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket i) ((Fᴴ*C*F)*ᵥQatlib.Foundations.PureStateMath.Ket j) := by
    calc
      _ = Qatlib.Foundations.PureStateMath.Inner (PauliFiniteEnvironmentEvolution.rowRelabel e F*ᵥQatlib.Foundations.PureStateMath.Ket i)
          (relabelGate e C*ᵥ(PauliFiniteEnvironmentEvolution.rowRelabel e F*ᵥQatlib.Foundations.PureStateMath.Ket j)) :=
        (compression_form _ _ _ _).symm
      _ = Qatlib.Foundations.PureStateMath.Inner (F*ᵥQatlib.Foundations.PureStateMath.Ket i) (C*ᵥ(F*ᵥQatlib.Foundations.PureStateMath.Ket j)) := by
        simp only [PauliFiniteEnvironmentEvolution.rowRelabel_mulVec]
        change Qatlib.Foundations.PureStateMath.Inner (relabelState e (F*ᵥQatlib.Foundations.PureStateMath.Ket i))
          (ApplyGate (relabelGate e C) (relabelState e (F*ᵥQatlib.Foundations.PureStateMath.Ket j)))=_
        rw [applyGate_relabelGate,inner_relabelState]
        rfl
      _ = _ := compression_form _ _ _ _
  simpa [Qatlib.Foundations.PureStateMath.Inner,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket] using hh

private theorem tensor_compression {O I A : Type*} [Fintype O] [Fintype I]
    [Fintype A] [DecidableEq A] (F : Matrix O I ℂ) (C : Matrix O O ℂ) :
    (F ⊗ₖ (1 : Matrix A A ℂ))ᴴ * (C ⊗ₖ (1 : Matrix A A ℂ)) *
        (F ⊗ₖ (1 : Matrix A A ℂ)) =
      (Fᴴ*C*F) ⊗ₖ (1 : Matrix A A ℂ) := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul]

/-- Exact compression of the actual environment-prefix word. This is the
compressed operator tensored with identity, not a full-output approximation. -/
theorem environment_compression (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    (environmentFrame n R hRn q s m d bw e h J ps primitive)ᴴ*
        matrix (signal n R hRn q s m d bw e h J ps primitive)*
        environmentFrame n R hRn q s m d bw e h J ps primitive=
      ((PauliClockWeightedSignal.frame n R hRn q s m d bw h J ps primitive)ᴴ*
        matrix (PauliClockWeightedSignal.instructions n R hRn q s m d bw h J ps primitive)*
        PauliClockWeightedSignal.frame n R hRn q s m d bw h J ps primitive) ⊗ₖ
          (1 : Matrix (Reg e) (Reg e) ℂ) := by
  rw [signal_matrix]
  unfold environmentFrame PaidClockPurifierPreparation.fenv
  erw [row_compression]
  exact tensor_compression (A:=Reg e)
    (PauliClockWeightedSignal.frame n R hRn q s m d bw h J ps primitive)
    (matrix (PauliClockWeightedSignal.instructions n R hRn q s m d bw h J ps primitive))

private theorem tensor_sub {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (M T : Matrix I I ℂ) :
    M ⊗ₖ (1 : Matrix A A ℂ)-T ⊗ₖ (1 : Matrix A A ℂ)=
      (M-T) ⊗ₖ (1 : Matrix A A ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.kronecker_apply,Matrix.sub_apply,sub_mul]

theorem environment_operator_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    ‖(environmentFrame n R hRn q s m d bw e h J ps primitive)ᴴ*
        matrix (signal n R hRn q s m d bw e h J ps primitive)*
        environmentFrame n R hRn q s m d bw e h J ps primitive-
      environmentTarget n R q m d bw e h J ps primitive‖ ≤ PauliClockWeightedSignal.error q s ps := by
  rw [environment_compression]
  change ‖_ ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)-
    PauliClockWeightedSignal.target n R q m d bw h J ps primitive ⊗ₖ (1 : Matrix (Reg e) (Reg e) ℂ)‖ ≤ _
  rw [tensor_sub,l2_norm_kronecker]
  exact (mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le).trans
    (PauliClockWeightedSignal.operator_error n R hRn q s m d bw h J ps primitive)

theorem prepare_output (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    PaidKnownHadamard.preparedState (preparation n R hRn q s m d bw e h J ps primitive Pprep)
        (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive))=
      environmentFrame n R hRn q s m d bw e h J ps primitive*ᵥ
        PaidClockPurifierPreparation.logicalState (n:=n) (e:=e) q Pprep :=
  PaidClockPurifierPreparation.prepare_output (n:=n) (e:=e) _ _ _ Pprep hP

private theorem expectation_error {I : Type*} [Fintype I] [DecidableEq I]
    (M T : Matrix I I ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState I) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (δ : ℝ)
    (hop : ‖M-T‖≤δ) : |(Qatlib.Foundations.PureStateMath.Inner ψ (M*ᵥψ)).re-(Qatlib.Foundations.PureStateMath.Inner ψ (T*ᵥψ)).re|≤δ := by
  have hn := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have hinner := norm_inner_le_norm (𝕜:=ℂ) (toEuclidean_fromVec ψ)
    (toEuclidean_fromVec ((M-T)*ᵥψ))
  rw [inner_euclidean_fromVec,hn,one_mul] at hinner
  have hv : ‖toEuclidean_fromVec ((M-T)*ᵥψ)‖≤δ := by
    calc
      _ ≤ ‖M-T‖*‖toEuclidean_fromVec ψ‖ := l2_norm_mulVec_fromVec_le _ _
      _ = ‖M-T‖ := by rw [hn,mul_one]
      _ ≤ _ := hop
  have he : (Qatlib.Foundations.PureStateMath.Inner ψ (M*ᵥψ)).re-(Qatlib.Foundations.PureStateMath.Inner ψ (T*ᵥψ)).re=
      (Qatlib.Foundations.PureStateMath.Inner ψ ((M-T)*ᵥψ)).re := by
    simp only [Matrix.sub_mulVec,Qatlib.Foundations.PureStateMath.Inner,dotProduct_sub,Complex.sub_re]
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (hinner.trans hv)

/-- The Gram target uses the actual paid prepared state, not a free rho. -/
theorem targetMean_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    |PaidKnownReadout.targetMean (preparation n R hRn q s m d bw e h J ps primitive Pprep)
        (signal n R hRn q s m d bw e h J ps primitive)
        (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive))-
      targetMean n R q m d bw e h J ps primitive Pprep| ≤ PauliClockWeightedSignal.error q s ps := by
  unfold PaidKnownReadout.targetMean
  rw [prepare_output n R hRn q s m d bw e h J ps primitive Pprep hP,compression_form]
  exact expectation_error _ _ _
    (PaidClockPurifierPreparation.logicalState_normalized (n:=n) (e:=e) q Pprep hP) _
    (environment_operator_error n R hRn q s m d bw e h J ps primitive)

noncomputable def physicalOutput (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    Qatlib.Foundations.PureStateMath.QState (Reg (totalWidth n R hRn q s m d bw e h J ps primitive+2)) :=
  Run 1 (reflectionCompile ((instructions n R hRn q s m d bw e br h J ps primitive Pprep).map interpret))
    (Qatlib.Foundations.PureStateMath.Ket (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive+2)))

theorem physicalOutput_eq_paid (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    physicalOutput n R hRn q s m d bw e br h J ps primitive Pprep=
      PaidKnownReadout.output (preparation n R hRn q s m d bw e h J ps primitive Pprep)
        (signal n R hRn q s m d bw e h J ps primitive)
        (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive)) br := by
  simp only [physicalOutput,PaidKnownReadout.output,ClockPaidReadout.paid_input_zero,instructions]

theorem physicalOutput_normalized (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    Qatlib.Foundations.PureStateMath.Normalized (physicalOutput n R hRn q s m d bw e br h J ps primitive Pprep) := by
  rw [physicalOutput_eq_paid]
  exact PaidKnownReadout.output_normalized _ _ _ br
    (preparation_legal n R hRn q s m d bw e h J ps primitive Pprep hP)

noncomputable def probability (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (outcome : Bool) : ℝ :=
  Qatlib.Foundations.PureStateMath.MeasureProb (physicalOutput n R hRn q s m d bw e br h J ps primitive Pprep)
    (PaidKnownReadout.outerEvent (totalWidth n R hRn q s m d bw e h J ps primitive) outcome)

noncomputable def mean (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) : ℝ :=
  probability n R hRn q s m d bw e br h J ps primitive Pprep false-
    probability n R hRn q s m d bw e br h J ps primitive Pprep true

theorem mean_eq_paid (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    mean n R hRn q s m d bw e br h J ps primitive Pprep=
      PaidKnownReadout.mean (preparation n R hRn q s m d bw e h J ps primitive Pprep)
        (signal n R hRn q s m d bw e h J ps primitive)
        (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive)) br := by
  simp only [mean,probability,physicalOutput_eq_paid,PaidKnownReadout.mean,PaidKnownReadout.probability]

/-- The actual physical false-minus-true Born signal from the full zero seed. -/
theorem mean_error (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    |mean n R hRn q s m d bw e br h J ps primitive Pprep-
      targetMean n R q m d bw e h J ps primitive Pprep| ≤
      PauliClockWeightedSignal.error q s ps+
        16*(FiniteKnownControlWhole.rotationCount (signal n R hRn q s m d bw e h J ps primitive):ℝ)/(2:ℝ)^br := by
  rw [mean_eq_paid]
  calc
    _ ≤ |PaidKnownReadout.mean (preparation n R hRn q s m d bw e h J ps primitive Pprep)
          (signal n R hRn q s m d bw e h J ps primitive)
          (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive)) br-
        PaidKnownReadout.targetMean (preparation n R hRn q s m d bw e h J ps primitive Pprep)
          (signal n R hRn q s m d bw e h J ps primitive)
          (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive))|+
      |PaidKnownReadout.targetMean (preparation n R hRn q s m d bw e h J ps primitive Pprep)
          (signal n R hRn q s m d bw e h J ps primitive)
          (ZeroStr (totalWidth n R hRn q s m d bw e h J ps primitive))-
        targetMean n R q m d bw e h J ps primitive Pprep| := abs_sub_le _ _ _
    _ ≤ 16*(FiniteKnownControlWhole.rotationCount (signal n R hRn q s m d bw e h J ps primitive):ℝ)/(2:ℝ)^br+
        PauliClockWeightedSignal.error q s ps := add_le_add
      (PaidKnownReadout.real_readout_error _ _ _ br
        (preparation_legal n R hRn q s m d bw e h J ps primitive Pprep hP)
        (signal_legal n R hRn q s m d bw e h J ps primitive))
      (targetMean_error n R hRn q s m d bw e h J ps primitive Pprep hP)
    _ = _ := add_comm _ _

theorem signal_length (n R : ℕ) (hRn : R ≤ n) (q s m d bw e : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool) :
    (signal n R hRn q s m d bw e h J ps primitive).length=
      PauliClockWeightedSignal.paidLength n R hRn q s m d bw h J ps primitive := by
  unfold signal
  erw [TaylorPrefixLift.prefixWord_length]
  exact PauliClockWeightedSignal.instructions_length n R hRn q s m d bw h J ps primitive

theorem instructions_length_le (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) :
    (instructions n R hRn q s m d bw e br h J ps primitive Pprep).length ≤
      Pprep.length+2*q+31*PauliClockWeightedSignal.paidLength n R hRn q s m d bw h J ps primitive+2 := by
  have hh := PaidKnownHadamard.instructions_length_le
    (preparation n R hRn q s m d bw e h J ps primitive Pprep)
    (signal n R hRn q s m d bw e h J ps primitive) br
  have hp : (preparation n R hRn q s m d bw e h J ps primitive Pprep).length=
      Pprep.length+2*q :=
    PaidClockPurifierPreparation.prepare_length (n:=n) (e:=e)
      (pool n R hRn q s h J ps) q
      (PauliClockWeightedSignal.auxiliaryWidth q m d bw primitive) Pprep
  rw [hp,signal_length] at hh
  exact hh

theorem resources (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions n R hRn q s m d bw e br h J ps primitive Pprep).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn q s m d bw e br h J ps primitive Pprep).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn q s m d bw e br h J ps primitive Pprep).map interpret))≤
        Pprep.length+2*q+31*PauliClockWeightedSignal.paidLength n R hRn q s m d bw h J ps primitive+2 := by
  refine ⟨PaidKnownHadamard.instructions_legal _ _ br
    (preparation_legal n R hRn q s m d bw e h J ps primitive Pprep hP),queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map] using
    instructions_length_le n R hRn q s m d bw e br h J ps primitive Pprep

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions n R hRn q s m d bw e br h J ps primitive Pprep))=
      (matrix (instructions n R hRn q s m d bw e br h J ps primitive Pprep))ᴴ :=
  matrix_wordAdjoint _ (resources n R hRn q s m d bw e br h J ps primitive Pprep hP).1

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (q s m d bw e br : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) (primitive : Bool)
    (Pprep : List (Instruction (n+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions n R hRn q s m d bw e br h J ps primitive Pprep)).map interpret) ∧
      (wordAdjoint (instructions n R hRn q s m d bw e br h J ps primitive Pprep)).length=
        (instructions n R hRn q s m d bw e br h J ps primitive Pprep).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions n R hRn q s m d bw e br h J ps primitive Pprep)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions n R hRn q s m d bw e br h J ps primitive Pprep)).map interpret))≤
        Pprep.length+2*q+31*PauliClockWeightedSignal.paidLength n R hRn q s m d bw h J ps primitive+2 := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (resources n R hRn q s m d bw e br h J ps primitive Pprep hP).1
  · simpa only [gateCount_reflectionCompile,List.length_map,wordAdjoint_length] using
      instructions_length_le n R hRn q s m d bw e br h J ps primitive Pprep

end QuantumAlgorithmResearch.DenseHistory.PaidPauliClockReadout
