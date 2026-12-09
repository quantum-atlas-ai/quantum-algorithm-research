/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.BlockEncoding.EncodingCore.PairedPrepareAccess
set_option warningAsError false
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.BlockEncoding

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge

open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LcuPostselect.ScaledLCU.LCUFixedPoint
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Qatlib.Concepts.PhaseGeometry.Phase
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def testPhase : Matrix Bool Bool ℂ :=
    Matrix.diagonal (fun b => if b then -Complex.I else 1)
noncomputable def gramReadoutCircuit (C : Matrix I I ℂ) (imag : Bool) : Circuit (Bool × I) :=
  [Step.gate (TensorGate Hadamard (1 : Matrix I I ℂ)), Step.gate (controlOracle C)] ++
  (if imag then [Step.gate (TensorGate testPhase (1 : Matrix I I ℂ))] else []) ++
  [Step.gate (TensorGate Hadamard (1 : Matrix I I ℂ))]

/-- Applying Hadamard to the readout bit produces the normalized sum or difference of the two
control amplitudes. -/
theorem paired_readout_hadamard (v : QState (Bool×I)) (b : Bool) (i : I) :
    (TensorGate Hadamard (1 : Matrix I I ℂ) *ᵥ v) (b,i) =
      (Real.sqrt 2 : ℂ)⁻¹*(v (false,i)+(if b then -v (true,i) else v (true,i))) := by
  cases b <;> simp [Matrix.mulVec,dotProduct,TensorGate,Hadamard,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,ite_mul]
  all_goals ring

/-- The controlled oracle applies `C` to the true branch and leaves the false branch unchanged. -/
theorem paired_readout_control (C : Matrix I I ℂ) (v : QState (Bool×I)) (b : Bool) (i : I) :
    (controlOracle C *ᵥ v) (b,i) =
      if b then (C *ᵥ (fun j => v (true,j))) i else v (false,i) := by
  cases b <;> simp [controlOracle,select,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

/-- The readout phase gate multiplies the true branch by negative imaginary unit and fixes the
false branch. -/
theorem paired_readout_phase (v : QState (Bool×I)) (b : Bool) (i : I) :
    (TensorGate testPhase (1 : Matrix I I ℂ) *ᵥ v) (b,i) =
      if b then -Complex.I*v (true,i) else v (false,i) := by
  cases b <;> simp [testPhase,TensorGate,Matrix.mulVec,dotProduct,
    Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]

/-- The Gram readout circuit has the stated sum-or-difference amplitude formula for real or
imaginary readout. -/
theorem gramReadoutCircuit_amplitude (C : Matrix I I ℂ) (psi : QState I) (imag b : Bool) (i : I) :
    (Run 1 (gramReadoutCircuit C imag) (TensorState (Qatlib.Foundations.PureStateMath.Ket false) psi)) (b,i) =
      (psi i+(if b then -1 else 1)*(if imag then -Complex.I else 1)*(C *ᵥ psi) i)/2 := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
    rw [inv_pow,sqrt2_sq]
    norm_num
  have hc : (C *ᵥ (fun j => (Real.sqrt 2 : ℂ)⁻¹*psi j)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (C *ᵥ psi) := by
    rw [show (fun j => (Real.sqrt 2 : ℂ)⁻¹*psi j) = (Real.sqrt 2 : ℂ)⁻¹ • psi by rfl,
      Matrix.mulVec_smul]
  let a : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have h1 : TensorGate Hadamard (1 : Matrix I I ℂ) *ᵥ TensorState (Qatlib.Foundations.PureStateMath.Ket false) psi =
      (fun p : Bool×I => a*psi p.2) := by
    ext ⟨b,i⟩
    rw [paired_readout_hadamard]
    cases b <;> simp [TensorState,Qatlib.Foundations.PureStateMath.Ket,a]
  have h2 : controlOracle C *ᵥ (fun p : Bool×I => a*psi p.2) =
      (fun p : Bool×I => a*(if p.1 then (C *ᵥ psi) p.2 else psi p.2)) := by
    ext ⟨b,i⟩
    rw [paired_readout_control]
    cases b
    · rfl
    · exact congrFun hc i
  have h3 : TensorGate testPhase (1 : Matrix I I ℂ) *ᵥ
      (fun p : Bool×I => a*(if p.1 then (C *ᵥ psi) p.2 else psi p.2)) =
      (fun p : Bool×I => if p.1 then a*(-Complex.I)*(C *ᵥ psi) p.2 else a*psi p.2) := by
    ext ⟨b,i⟩
    rw [paired_readout_phase]
    cases b <;> simp only [Bool.false_eq_true,if_true,if_false]
    ring
  cases imag <;> cases b <;>
    simp only [gramReadoutCircuit,Bool.false_eq_true,if_false,if_true,
      List.append_nil,List.cons_append,List.nil_append,run_gate,run_nil,ApplyGate]
  all_goals rw [h1,h2]
  all_goals first | rw [h3] | skip
  all_goals rw [paired_readout_hadamard]
  all_goals simp only [Bool.false_eq_true,if_false,if_true]
  all_goals dsimp only [a]
  all_goals ring_nf
  all_goals norm_num [hs]
  all_goals ring

/-- The readout phase gate `testPhase` is unitary. -/
theorem testPhase_unitary : testPhase ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext b c
  cases b <;> cases c <;> simp [testPhase,Matrix.mul_apply]

/-- The difference of the two squared readout amplitudes extracts the selected real or imaginary
part of the scalar inner product. -/
theorem paired_readout_scalar (x y : ℂ) (imag : Bool) :
    ‖(x+(if imag then -Complex.I else 1)*y)/2‖^2-
      ‖(x-(if imag then -Complex.I else 1)*y)/2‖^2 =
      if imag then (star x*y).im else (star x*y).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  cases imag <;> simp [Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  all_goals ring

/-- For a unitary `C` and normalized input, the Gram readout circuit extracts the real or
imaginary expectation value with the stated gate count. -/
theorem paired_gram_actual_complex_readout : ∀ (C : Matrix I I ℂ) (psi : QState I),
    C ∈ Matrix.unitaryGroup I ℂ → Normalized psi →
    (∀ imag : Bool, IsUnitaryCircuit (gramReadoutCircuit C imag) ∧
      GateCount (gramReadoutCircuit C imag)=if imag then 4 else 3) ∧
    (∀ imag : Bool, MeasureProb (Run 1 (gramReadoutCircuit C imag) (TensorState (Qatlib.Foundations.PureStateMath.Ket false) psi))
      {x | x.1=false}-MeasureProb
      (Run 1 (gramReadoutCircuit C imag) (TensorState (Qatlib.Foundations.PureStateMath.Ket false) psi)) {x | x.1=true} =
      if imag then (Qatlib.Foundations.PureStateMath.Inner psi (C *ᵥ psi)).im else (Qatlib.Foundations.PureStateMath.Inner psi (C *ᵥ psi)).re) := by
  intro C psi hC _
  constructor
  · intro imag
    constructor
    · have hH := tensorGate_unitary hadamard_unitary
        (show (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ by simp)
      have hS := tensorGate_unitary testPhase_unitary
        (show (1 : Matrix I I ℂ) ∈ Matrix.unitaryGroup I ℂ by simp)
      cases imag
      · simp only [gramReadoutCircuit,Bool.false_eq_true,if_false,List.append_nil,
          List.cons_append,List.nil_append,isUnitaryCircuit_gate]
        exact ⟨hH,controlOracle_unitary hC,hH,isUnitaryCircuit_nil⟩
      · simp only [gramReadoutCircuit,if_true,List.cons_append,List.nil_append,isUnitaryCircuit_gate]
        exact ⟨hH,controlOracle_unitary hC,hS,hH,isUnitaryCircuit_nil⟩
    · cases imag <;> simp [gramReadoutCircuit]
  · intro imag
    simp only [MeasureProb,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,
      Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      BornProb,gramReadoutCircuit_amplitude]
    simp only [Finset.sum_const_zero,zero_add,add_zero,one_mul,neg_one_mul]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, (if imag then (star (psi i)*(C *ᵥ psi) i).im else
          (star (psi i)*(C *ᵥ psi) i).re) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [neg_mul,sub_eq_add_neg] using paired_readout_scalar (psi i) ((C *ᵥ psi) i) imag
      _ = _ := by
        cases imag <;> simp only [Bool.false_eq_true,if_false,if_true,Qatlib.Foundations.PureStateMath.Inner,dotProduct,
          Complex.re_sum,Complex.im_sum,Pi.star_apply]

noncomputable def complexPairPhase : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then Complex.I else 1)

/-- The complex paired preparation phase gate is unitary. -/
theorem complexPairPhase_unitary : complexPairPhase ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  ext b c
  cases b <;> cases c <;> simp [complexPairPhase,Matrix.mul_apply]

/-- The concrete paired preparation encodes half the identity-plus-imaginary-Pauli-Z sum,
succeeds with probability one half, and uses three gates. -/
theorem paired_prepare_complex_actual_consumer :
  let PL := Hadamard
  let PR := complexPairPhase*Hadamard
  let U := fun j : Bool => TensorGate (1 : Matrix Unit Unit ℂ)
    (if j then PauliZ else (1 : Matrix Bool Bool ℂ))
  let F := pairedFrame (I := Bool) false ()
  compress F (pairedBody PL PR U) F =
    (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ)+Complex.I • PauliZ) ∧
  postselectionProbability (pairedBody PL PR U) F F (Qatlib.Foundations.PureStateMath.Ket false)=1/2 ∧
  ConditionalState (postselectionVector (pairedBody PL PR U) F F (Qatlib.Foundations.PureStateMath.Ket false)) ≠ none ∧
  GateCount (pairedCircuit PL PR U)=3 := by
  (try dsimp only)
  let U := fun j : Bool => TensorGate (1 : Matrix Unit Unit ℂ)
    (if j then PauliZ else (1 : Matrix Bool Bool ℂ))
  let PR := complexPairPhase*Hadamard
  let F := pairedFrame (I := Bool) false ()
  let B := pairedBody Hadamard PR U
  have hPR : PR ∈ Matrix.unitaryGroup Bool ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem complexPairPhase_unitary hadamard_unitary
  have hU : ∀ j, U j ∈ Matrix.unitaryGroup (Unit×Bool) ℂ := by
    intro j
    cases j
    · exact tensorGate_unitary (by simp) (by simp)
    · exact tensorGate_unitary (by simp) pauliZ_unitary
  have hcorner := (paired_prepare_actual_corner_and_word Hadamard PR U false ()
    hadamard_unitary hPR hU).2.1
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by rw [inv_pow,sqrt2_sq]; norm_num
  have hC : compress F B F = (1/2 : ℂ) • ((1 : Matrix Bool Bool ℂ)+Complex.I • PauliZ) := by
    rw [hcorner]
    ext i j
    simp [Matrix.sum_apply,Matrix.smul_apply,compress_encodingFiber_eq,
      Hadamard,PR,complexPairPhase,Matrix.diagonal_mul,U,TensorGate,
      Matrix.one_apply,Complex.conj_ofReal]
    ring_nf
    norm_num [hs]
    ring
  have hv : postselectionVector B F F (Qatlib.Foundations.PureStateMath.Ket false) =
      (fun b : Bool => if b then 0 else (1+Complex.I)/2) := by
    rw [postselectionVector,hC]
    ext b
    cases b <;> simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,PauliZ]
    all_goals ring
  have hp : postselectionProbability B F F (Qatlib.Foundations.PureStateMath.Ket false) = 1/2 := by
    rw [postselectionProbability_eq_norm_sq (pairedFrame_isometry false ()),stateVector_norm_sq,hv]
    norm_num [MeasureProb,BornProb,Fintype.sum_bool,Complex.norm_def,Complex.normSq_apply,div_pow]
  refine ⟨hC,hp,?_,by simp [pairedCircuit]⟩
  intro hn
  have hzero := (conditionalState_eq_none_iff _).mp hn
  rw [hv] at hzero
  have h := congrFun hzero false
  norm_num [Complex.ext_iff] at h

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore.Encoding
open Matrix Qatlib.Concepts.PhaseGeometry.Phase
open scoped Classical BigOperators Matrix.Norms.L2Operator

noncomputable def pairedLCUAdjointWord {J K I : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (PL PR : Matrix J J ℂ) (U : J → Matrix (K×I) (K×I) ℂ) :
    List (AdjointStep (J×(K×I))) :=
  [.gate (TensorGate PLᴴ (1 : Matrix (K×I) (K×I) ℂ)), .gate (select U),
    .gate (TensorGate PR (1 : Matrix (K×I) (K×I) ℂ))]

/-- Under the coefficient, encoding, and amplitude bounds, paired LCU admits fixed-point
amplification with the stated result and exact resource counts. -/
theorem paired_lcu_fixed_point_consumer {J K I : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (PL PR : Matrix J J ℂ) (U : J → Matrix (K×I) (K×I) ℂ)
    (A : J → Matrix I I ℂ) (y : J → ℂ) (jtag : J) (ktag : K)
    (α β ε₁ ε₂ : ℝ) (B : Matrix (J×(K×I)) (J×(K×I)) ℂ)
    (ψ : QState I) (j₀ : J×(K×I)) (b η : ℝ)
    (hPL : PL ∈ Matrix.unitaryGroup J ℂ) (hPR : PR ∈ Matrix.unitaryGroup J ℂ)
    (hα : 0 < α) (hβ : 0 < β) (hε₁ : 0 ≤ ε₁) (hy : (∑ j, ‖y j‖) ≤ β)
    (hcoeff : (∑ j, ‖(β : ℂ)*(star (PL j jtag)*PR j jtag)-y j‖) ≤ ε₁)
    (henc : ∀ j, BlockEncoding (A j) (U j) (encodingFiber ktag) (encodingFiber ktag) α ε₂)
    (hB : B ∈ Matrix.unitaryGroup (J×(K×I)) ℂ) (hψ : Normalized ψ)
    (hprepare : B *ᵥ Qatlib.Foundations.PureStateMath.Ket j₀ = pairedFrame jtag ktag *ᵥ ψ)
    (hb : 0 < b) (hb1 : b ≤ 1) (hη : 0 < η) (hη1 : η < 1)
    (hgap : α*ε₁+β*ε₂ < ‖stateVector ((∑ j, y j • A j) *ᵥ ψ)‖)
    (hlower : b ≤ (‖stateVector ((∑ j, y j • A j) *ᵥ ψ)‖-(α*ε₁+β*ε₂))/(α*β)) :
    let F := pairedFrame (I := I) jtag ktag
    let cs := pairedLCUAdjointWord PL PR U
    ∃ r : ℕ,
      LCUFixedPoint.Result 1 B cs (∑ j, y j • A j) F F (α*β) (α*ε₁+β*ε₂) ψ j₀ η r ∧
      preparedDataQueries (LCUFixedPoint.word F j₀ cs r) = 0 ∧
      preparedInputQueries (LCUFixedPoint.word F j₀ cs r) = 3^r ∧
      preparedFixedGates (LCUFixedPoint.word F j₀ cs r) = 4*3^r-1 := by
  (try dsimp only)
  let cs := pairedLCUAdjointWord PL PR U
  let F := pairedFrame (I := I) jtag ktag
  have hfixed : ∀ G, AdjointStep.gate G ∈ cs →
      G ∈ Matrix.unitaryGroup (J×(K×I)) ℂ := by
    intro G hG
    simp [cs, pairedLCUAdjointWord] at hG
    rcases hG with rfl|rfl|rfl
    · exact tensorGate_unitary (adjoint_unitary hPL) (by simp)
    · exact select_unitary U (fun j => (henc j).unitary)
    · exact tensorGate_unitary hPR (by simp)
  have heval : evaluate (1 : Matrix (J×(K×I)) (J×(K×I)) ℂ) cs = pairedBody PL PR U := by
    simp [cs, pairedLCUAdjointWord, evaluate, instructionMatrix, pairedBody, Matrix.mul_assoc]
  have hE : BlockEncoding (∑ j, y j • A j) (evaluate 1 cs) F F (α*β) (α*ε₁+β*ε₂) := by
    rw [heval]
    exact paired_prepare_absolute_error_corrected PL PR U A y jtag ktag α β ε₁ ε₂
      hPL hPR hα hβ hε₁ hy hcoeff henc
  obtain ⟨r, hresult, hq, hi, hg⟩ := LCUFixedPoint.result_of_lower 1 B cs _ F F _ _ ψ j₀ b η
    (by simp) hB hfixed hE hψ hprepare hb hb1 hη hη1 hgap hlower
  refine ⟨r, hresult, ?_, hi, ?_⟩
  · simpa [cs, pairedLCUAdjointWord, adjointQueryCount] using hq
  · have hcount : adjointGateCount cs = 3 := rfl
    rw [hcount] at hg
    apply hg.trans
    have hp : 0 < 3^r := by positivity
    omega

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore.Encoding

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression
open Matrix Qatlib.Concepts.BlockEncoding
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore.Encoding Qatlib.Concepts.PhaseGeometry.Phase
open scoped Classical Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

private def toyScale (j : Bool) : ℝ := if j then 2 else 1
private def toyC (j : Bool) : ℂ := if j then Complex.I else 1
private noncomputable def toyA (j : Bool) : Matrix (Bool×Unit) Unit ℂ :=
  toyScale j • encodingFiber false

/-- The scaled complex rectangular example admits fixed-point amplification with equal data and
input query counts and the stated fixed gate count. -/
theorem scaled_complex_rectangular_regression :
    let F := encodingFiber (I := Unit) false
    let d := scaledLCUCoefficients toyC toyScale
    let V := select (phaseAbsorbed d (fun _ => (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)))
    let cs := scaledLCUAdjointWord (H := Bool×Unit) d false
    ∃ r : ℕ,
      LCUFixedPoint.Result V 1 cs (∑ j, toyC j • toyA j)
        (tagFrame false (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)) (tagFrame false F)
        3 0 (Qatlib.Foundations.PureStateMath.Ket ()) (false,(false,())) (1/2) r ∧
      preparedDataQueries (LCUFixedPoint.word (tagFrame false (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)) (false,(false,())) cs r) = 3^r ∧
      preparedInputQueries (LCUFixedPoint.word (tagFrame false (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)) (false,(false,())) cs r) = 3^r ∧
      preparedFixedGates (LCUFixedPoint.word (tagFrame false (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)) (false,(false,())) cs r) = 3*3^r-1 := by
  let F := encodingFiber (I := Unit) false
  have henc (j : Bool) : BlockEncoding (toyA j) (1 : Matrix (Bool×Unit) (Bool×Unit) ℂ)
      1 F (toyScale j) 0 := by
    refine ⟨by simp, by simp [IsIsometry], encodingFiber_isIsometry false,
      ?_, le_rfl, ?_⟩
    · cases j <;> norm_num [toyScale]
    · simp [toyA, F, compress]
  have hmass : 0 < coefficientMass (scaledLCUCoefficients toyC toyScale) := by
    norm_num [coefficientMass, scaledLCUCoefficients, toyC, toyScale, Fintype.sum_bool, norm_mul]
  have hscale : (∑ j, ‖toyC j‖*toyScale j) = 3 := by
    norm_num [toyC, toyScale, Fintype.sum_bool]
  have hsquare : ‖stateVector ((∑ j, toyC j • toyA j) *ᵥ Qatlib.Foundations.PureStateMath.Ket ())‖^2 = 5 := by
    rw [stateVector_norm_sq]
    simp only [MeasureProb, BornProb]
    simp_rw [← Complex.normSq_eq_norm_sq]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, toyC, toyA, toyScale,
      encodingFiber, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Qatlib.Foundations.PureStateMath.Ket, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hs : 1 ≤ ‖stateVector ((∑ j, toyC j • toyA j) *ᵥ Qatlib.Foundations.PureStateMath.Ket ())‖ := by
    nlinarith [norm_nonneg (stateVector ((∑ j, toyC j • toyA j) *ᵥ Qatlib.Foundations.PureStateMath.Ket ()))]
  have hprepare : (1 : Matrix (Bool×(Bool×Unit)) (Bool×(Bool×Unit)) ℂ) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,(false,())) = tagFrame false F *ᵥ Qatlib.Foundations.PureStateMath.Ket () := by
    rw [Matrix.one_mulVec]
    ext ⟨j,k,i⟩
    cases j <;> cases k <;> cases i <;>
      simp [tagFrame, F, encodingFiber, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec,
          dotProduct]
  have h := scaled_lcu_fixed_point_consumer false toyA (fun _ => 1) 1 F toyC toyScale
    (fun _ => 0) 1 (Qatlib.Foundations.PureStateMath.Ket ()) (false,(false,())) (1/3) (1/2) henc hmass
    (by simp) (normalized_ket ()) hprepare (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp only [mul_zero, Finset.sum_const_zero]; linarith)
    (by rw [hscale]; simp only [mul_zero, Finset.sum_const_zero, sub_zero];
        exact (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 3)))
  simpa only [hscale, mul_zero, Finset.sum_const_zero] using h

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression
open Matrix Qatlib.Concepts.BlockEncoding
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore.Encoding Qatlib.Concepts.PhaseGeometry.Phase
open scoped Classical Matrix.Norms.L2Operator

/-- The amplified identity example succeeds with probability one and uses three to the
amplification depth input queries. -/
theorem identity_success (r : ℕ) :
    postselectionProbability
      (evaluatePrepared (1 : Matrix Unit Unit ℂ) 1 (LCUFixedPoint.word (1 : Matrix Unit Unit ℂ) () [] r))
      (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ) (Qatlib.Foundations.PureStateMath.Ket ()) = 1 ∧
    preparedInputQueries (LCUFixedPoint.word (1 : Matrix Unit Unit ℂ) () [] r) = 3^r := by
  have he : BlockEncoding (1 : Matrix Unit Unit ℂ)
      (evaluate (1 : Matrix Unit Unit ℂ) []) 1 1 1 0 := by
    refine ⟨by simp [evaluate], by simp [IsIsometry], by simp [IsIsometry],
      by norm_num, le_rfl, ?_⟩
    simp [evaluate, compress]
  have h := (lcu_postselection_amplification.2 1 1 [] 1 1 1 1 0 (Qatlib.Foundations.PureStateMath.Ket ()) ()
    (by simp) (by simp) (by simp) he (normalized_ket ()) (by simp)).2 r
  have hn : ‖stateVector (Qatlib.Foundations.PureStateMath.Ket () : QState Unit)‖ = 1 :=
    (normalized_iff_stateVector_norm _).mp (normalized_ket ())
  have hp : postselectionProbability (evaluate (1 : Matrix Unit Unit ℂ) []) (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ) (Qatlib.Foundations.PureStateMath.Ket ()) = 1 := by
    rw [postselectionProbability_eq_norm_sq (L := 1) (by simp [IsIsometry])]
    simp [evaluate, postselectionVector, compress, hn]
  have hf := h.2.2.2.2.1
  rw [hp, sub_self, zero_pow (by positivity : (3 : ℕ)^r ≠ 0)] at hf
  exact ⟨by linarith, h.2.2.1⟩

example : postselectionProbability
    (evaluatePrepared (1 : Matrix Unit Unit ℂ) 1 (LCUFixedPoint.word (1 : Matrix Unit Unit ℂ) () [] 0))
    (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ) (Qatlib.Foundations.PureStateMath.Ket ()) = 1 := (identity_success 0).1

/-- The unit paired LCU example admits fixed-point amplification with zero data queries and the
stated input query and gate counts. -/
theorem paired_unit_regression :
    let F := pairedFrame (I := Unit) () ()
    let cs := pairedLCUAdjointWord (1 : Matrix Unit Unit ℂ) 1
      (fun _ : Unit => (1 : Matrix (Unit×Unit) (Unit×Unit) ℂ))
    ∃ r : ℕ, LCUFixedPoint.Result 1 1 cs 1 F F 1 0 (Qatlib.Foundations.PureStateMath.Ket ()) ((),((),())) (1/2) r ∧
      preparedDataQueries (LCUFixedPoint.word F ((),((),())) cs r) = 0 ∧
      preparedInputQueries (LCUFixedPoint.word F ((),((),())) cs r) = 3^r ∧
      preparedFixedGates (LCUFixedPoint.word F ((),((),())) cs r) = 4*3^r-1 := by
  have he (_ : Unit) : BlockEncoding (1 : Matrix Unit Unit ℂ)
      (1 : Matrix (Unit×Unit) (Unit×Unit) ℂ) (encodingFiber ()) (encodingFiber ()) 1 0 := by
    refine ⟨by simp, encodingFiber_isIsometry (), encodingFiber_isIsometry (),
      by norm_num, le_rfl, ?_⟩
    have hf := encodingFiber_isIsometry (J := Unit) (I := Unit) ()
    unfold IsIsometry at hf
    simp [compress, hf]
  have hn : ‖stateVector (Qatlib.Foundations.PureStateMath.Ket () : QState Unit)‖ = 1 :=
    (normalized_iff_stateVector_norm _).mp (normalized_ket ())
  have hprepare : (1 : Matrix (Unit×(Unit×Unit)) (Unit×(Unit×Unit)) ℂ) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket ((),((),())) = pairedFrame () () *ᵥ Qatlib.Foundations.PureStateMath.Ket () := by
    ext ⟨⟨⟩,⟨⟨⟩,⟨⟩⟩⟩
    simp [pairedFrame, prepareLift, encodingFiber, Matrix.mulVec, Matrix.mul_apply, dotProduct,
        Qatlib.Foundations.PureStateMath.Ket]
  have h := paired_lcu_fixed_point_consumer (1 : Matrix Unit Unit ℂ) 1 (fun _ : Unit => 1)
    (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ => 1) () () 1 1 0 0
    1 (Qatlib.Foundations.PureStateMath.Ket ()) ((),((),())) 1 (1/2) (by simp) (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by simp) (by simp) he (by simp) (normalized_ket ())
    hprepare (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [Fintype.sum_unique, one_smul, Matrix.one_mulVec, mul_zero, zero_mul, add_zero, hn] using (show (0 : ℝ) < 1 by norm_num))
    (by simpa only [Fintype.sum_unique, one_smul, Matrix.one_mulVec, mul_zero, zero_mul, add_zero, sub_zero, one_mul, div_one, hn] using (show (1 : ℝ) ≤ 1 by norm_num))
  simpa only [Fintype.sum_unique, one_smul, one_mul, mul_zero, zero_mul, add_zero] using h

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression

namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression
open Matrix Qatlib.Concepts.BlockEncoding
open QuantumAlgorithmResearch.MultivarQsp.EncodingCore.Encoding Qatlib.Concepts.PhaseGeometry.Phase
open scoped Classical Matrix.Norms.L2Operator

example :
    ‖stateVector (postselectionVector (1 : Matrix Unit Unit ℂ) 1 1 (Qatlib.Foundations.PureStateMath.Ket ())) -
      (1/2 : ℝ)⁻¹ • stateVector (((1/2 : ℝ) • (1 : Matrix Unit Unit ℂ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket ())‖ ≤ 0 := by
  have he : BlockEncoding ((1/2 : ℝ) • (1 : Matrix Unit Unit ℂ))
      (evaluate (1 : Matrix Unit Unit ℂ) []) 1 1 (1/2) 0 := by
    refine ⟨by simp [evaluate], by simp [IsIsometry], by simp [IsIsometry],
      by norm_num, le_rfl, ?_⟩
    simp [evaluate, compress]
  have hn : ‖stateVector (((1/2 : ℝ) • (1 : Matrix Unit Unit ℂ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket ())‖ = 1/2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    change ‖(1/2 : ℝ) • stateVector
        (Qatlib.Foundations.PureStateMath.Ket () : QState Unit)‖ = 1/2
    rw [norm_smul, (normalized_iff_stateVector_norm _).mp (normalized_ket ())]
    norm_num
  have h := lcu_relative_postselected_output_error 1 1 [] _ 1 1 (1/2) 0 (Qatlib.Foundations.PureStateMath.Ket ()) ()
    (by simp) (by simp) (by simp) he (normalized_ket ()) (by simp) (by rw [hn]; norm_num)
  simpa only [evaluate, zero_div] using h.1

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore.LCUFixedPointRegression
