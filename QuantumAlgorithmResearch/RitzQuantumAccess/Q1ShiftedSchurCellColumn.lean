import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCoherentSignedPrep
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellFourier
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellColumn
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open ShiftedSchurPhaseContext
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps ShiftedSchurSignedPrep.phaseSteps

/-- q is the physical cell address, while every coefficient retains the
ORIGINAL frequency k. No copy of k is retained in the physical output. -/
noncomputable def atCell (m qw b qe s : ℕ) (k q l : Fin (2^m)) (e : Fin 2)
    (u v : ℝ) : Qatlib.Foundations.PureStateMath.QState (Reg (ShiftedSchurCellFourier.width m qw b qe s)) :=
  let w := Complex.exp (((Real.pi/(2:ℝ)^m*(k.val:ℝ) : ℝ) : ℂ)*Complex.I)
  ((u:ℂ)/(Real.sqrt 2:ℂ)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e false false)+
  (((u:ℂ)/(Real.sqrt 2:ℂ))*w^2) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e true false)+
  ((v:ℂ)*(Complex.I*w)) • Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e false true)

private theorem run_add {W : ℕ} (gs : List (ReflectionGate W))
    (u v : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    Run (1 : Matrix (Reg W) (Reg W) ℂ) (reflectionCompile gs) (u+v)=
      Run 1 (reflectionCompile gs) u+Run 1 (reflectionCompile gs) v := by
  simp only [run_reflectionCompile,reflectionApplyGate_add]

private theorem sum_three {I J : Type} [Fintype I] [Fintype J]
    (f : J → ℂ) (c0 c1 c2 : ℂ) (z0 z1 z2 : J → Qatlib.Foundations.PureStateMath.QState I) :
    c0 • (∑ q, f q • z0 q)+c1 • (∑ q, f q • z1 q)+c2 • (∑ q, f q • z2 q)=
      ∑ q, f q • (c0 • z0 q+c1 • z1 q+c2 • z2 q) := by
  simp only [Finset.smul_sum,smul_add,Finset.sum_add_distrib,smul_smul,mul_comm]

theorem cell_column_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) (u v : ℝ) :
    Run 1 (reflectionCompile (ShiftedSchurCellFourier.cellSteps m qw b qe s))
      (ShiftedSchurSignedPrep.column m qw b qe s k l e u v) =
      ∑ q : Fin (2^m), QFTMatrix (2^m) q k • atCell m qw b qe s k q l e u v := by
  unfold ShiftedSchurSignedPrep.column
  rw [run_add,run_add]
  simp only [run_reflectionCompile_smul,ShiftedSchurCellFourier.cell_clean_run]
  exact sum_three (fun q => QFTMatrix (2^m) q k) _ _ _
    (fun q => Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e false false))
    (fun q => Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e true false))
    (fun q => Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e false true))

/-- Literal paid source/PREP/source/phase/QFT execution. Original k is used
only in the numerical amplitudes; the physical output address is cell q. -/
theorem clean_run (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) :
    let theta := ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e
    Run 1 (reflectionCompile (ShiftedSchurCellFourier.steps m qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)) =
      ∑ q : Fin (2^m), QFTMatrix (2^m) q k •
        atCell m qw b qe s k q l e (Real.cos theta) (Real.sin theta) := by
  rw [ShiftedSchurCellFourier.steps,reflectionCompile_append,run_append]
  have hp := ShiftedSchurSignedPrep.clean_run m qw b qe s k l e
  have hc := cell_column_run m qw b qe s k l e
    (Real.cos (ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e))
    (Real.sin (ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e))
  exact (congrArg (Run (1 : Matrix (Reg (ShiftedSchurCellFourier.width m qw b qe s)) _ ℂ)
    (reflectionCompile (ShiftedSchurCellFourier.cellSteps m qw b qe s))) hp).trans hc

abbrev width (n t : ℕ) := ShiftedSchurCoherentSignedPrep.width n t

/-- The explicit physical cell/Fourier target, independent of the native
approximating word. Frequencies may interfere at the same cell/row address. -/
noncomputable def idealState (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
  ∑ a : ValidLabel n, alpha a • ∑ q : Fin (2^n), QFTMatrix (2^n) q a.val.1 •
    atCell n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 q a.val.2.1 a.val.2.2
      (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2))
      (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2))

theorem ideal_cell_run (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Run (I := Reg (width n t)) 1 (reflectionCompile (n := width n t)
      (ShiftedSchurCellFourier.cellSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
      (ShiftedSchurCoherentSignedPrep.idealState n t alpha)=idealState n t alpha := by
  unfold ShiftedSchurCoherentSignedPrep.idealState idealState
  rw [run_reflectionCompile_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [run_reflectionCompile_smul]
  exact congrArg (fun psi => alpha a • psi) (cell_column_run n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 a.val.2.1 a.val.2.2 _ _)

private theorem cell_norm (n t : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (width n t))) :
    ‖toEuclidean_fromVec (Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurCellFourier.cellSteps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1))) psi)‖ =
      ‖toEuclidean_fromVec psi‖ := by
  rw [run_reflectionCompile]
  exact norm_applyGate_of_mem_unitaryGroup (reflectionProgramMatrix_unitary _
    (ShiftedSchurCellFourier.cell_resources n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)).1) psi

/-- Uniform clean-code L2 error of the SAME complete cell-column word.
No per-label triangle inequality or retained-frequency copy is used. -/
theorem coherent_error (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec
      (Run (I := Reg (width n t)) 1 (reflectionCompile (n := width n t)
        (ShiftedSchurCellFourier.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
        (ShiftedSchurCoherentSignedPrep.inputState n t alpha)-idealState n t alpha)‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ := by
  let b := 2*t+8
  let qw := 2*t+2*n+12
  let P : Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) → Qatlib.Foundations.PureStateMath.QState (Reg (width n t)) :=
    Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurCellFourier.cellSteps n qw b b (b-1)))
  let y := Run (I := Reg (width n t)) 1 (reflectionCompile
    (ShiftedSchurSignedPrep.steps n qw b b (b-1)))
    (ShiftedSchurCoherentSignedPrep.inputState n t alpha)
  let y' := ShiftedSchurCoherentSignedPrep.idealState n t alpha
  have hr : Run (I := Reg (width n t)) 1 (reflectionCompile
      (ShiftedSchurCellFourier.steps n qw b b (b-1)))
      (ShiftedSchurCoherentSignedPrep.inputState n t alpha)=P y := by
    rw [ShiftedSchurCellFourier.steps,reflectionCompile_append,run_append]
  have hi : P y'=idealState n t alpha := ideal_cell_run n t alpha
  have hd : P y-idealState n t alpha=P (y-y') := by
    rw [← hi]
    exact (run_sub 1 _ _ _).symm
  have hn := cell_norm n t (y-y')
  have hm := ShiftedSchurCoherentSignedPrep.coherent_error n t alpha
  have hfirst := congrArg (fun psi => ‖toEuclidean_fromVec (psi-idealState n t alpha)‖) hr
  exact hfirst.trans_le ((congrArg (fun psi => ‖toEuclidean_fromVec psi‖) hd).trans_le
    (hn.trans_le hm))

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurCellColumn
