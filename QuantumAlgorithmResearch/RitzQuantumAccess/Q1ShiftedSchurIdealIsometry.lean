import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellColumn
import Qatlib.Concepts.WalkFind.SearchAlgorithm.FiniteBasisPadding
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.BlockEncoding.EncodingCore
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! bounded consumer. The EXISTING explicit ideal cell target has
exact Euclidean norm on all ValidLabel superpositions. Its three ideal root
coefficients, actual address injection, actual phase word and actual positive
cell QFT supply the proof. No correct-ideal or isometry premise is supplied.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurIdealIsometry
open Qatlib Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel idealCoeffs coefficientState)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurCellFourier.steps ShiftedSchurCellFourier.cellSteps

private theorem real_div_sqrt_two_sq (u : ℝ) :
    ‖(u:ℂ)/(Real.sqrt 2:ℂ)‖^2=u^2/2 := by
  rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    div_pow,sq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem ideal_row_norm_sq (n : ℕ) (a : ValidLabel n) :
    (∑ r : Fin 3, ‖idealCoeffs n a r‖^2)=1 := by
  let p := ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2
  have hp := ShiftedSchurPhysicalColumnError.physical_probability_bounds
    n a.val.1 a.val.2.1 a.val.2.2
  have hp0 : 0≤p := hp.1
  have hc0 : 0≤1-p := sub_nonneg.mpr hp.2
  rw [Fin.sum_univ_three]
  change ‖(Real.sqrt p:ℂ)/(Real.sqrt 2:ℂ)‖^2+
      ‖(Real.sqrt p:ℂ)/(Real.sqrt 2:ℂ)‖^2+‖(Real.sqrt (1-p):ℂ)‖^2=1
  simp only [real_div_sqrt_two_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Real.sq_sqrt hp0,Real.sq_sqrt hc0]
  ring

/-- Orthogonal actual label/row padding preserves the full weighted norm;
there is no per-label triangle inequality or frequency-count factor. -/
theorem coefficientState_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (coefficientState n t alpha (idealCoeffs n))‖=
      ‖toEuclidean_fromVec alpha‖ := by
  let gamma (z : ValidLabel n × Fin 3) : ℂ := alpha z.1*idealCoeffs n z.1 z.2
  have hsq : ‖toEuclidean_fromVec gamma‖^2=‖toEuclidean_fromVec alpha‖^2 := by
    calc
      _ = ∑ a : ValidLabel n, ∑ r : Fin 3, ‖alpha a‖^2*‖idealCoeffs n a r‖^2 := by
        rw [norm_toEuclidean_fromVec_sq,Fintype.sum_prod_type]
        simp only [gamma,norm_mul,mul_pow]
      _ = ∑ a : ValidLabel n, ‖alpha a‖^2*(∑ r : Fin 3, ‖idealCoeffs n a r‖^2) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ = ∑ a : ValidLabel n, ‖alpha a‖^2 := by simp only [ideal_row_norm_sq,mul_one]
      _ = _ := (norm_toEuclidean_fromVec_sq alpha).symm
  have hgamma : ‖toEuclidean_fromVec gamma‖=‖toEuclidean_fromVec alpha‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hpad : ‖toEuclidean_fromVec (coefficientState n t alpha (idealCoeffs n))‖=
      ‖toEuclidean_fromVec gamma‖ :=
    isometry_mulVec_norm
      (finiteBasisPadding_isometry
        (ShiftedSchurCoherentMagnitude.labelAddress n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1))
        (ShiftedSchurCoherentMagnitude.labelAddress_injective n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1))) gamma
  exact hpad.trans hgamma

private theorem word_norm {W : ℕ} (gs : List (ReflectionGate W))
    (hgs : reflectionLegal gs) (psi : Qatlib.Foundations.PureStateMath.QState (Reg W)) :
    ‖toEuclidean_fromVec (Run (I := Reg W) 1 (reflectionCompile (n := W) gs) psi)‖=
      ‖toEuclidean_fromVec psi‖ := by
  rw [run_reflectionCompile]
  exact norm_applyGate_of_mem_unitaryGroup (reflectionProgramMatrix_unitary gs hgs) psi

theorem signed_idealState_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (ShiftedSchurCoherentSignedPrep.idealState n t alpha)‖=
      ‖toEuclidean_fromVec alpha‖ := by
  let gs := ShiftedSchurSignedPrep.phaseSteps n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1)
  have hl : reflectionLegal gs := by
    dsimp only [gs,ShiftedSchurSignedPrep.phaseSteps]
    exact knownWireMapList_legal _ _ (q1_shifted_schur_phase_resources n).1
  have hr := ShiftedSchurCoherentSignedPrep.ideal_phase_run n t alpha
  calc
    _ = ‖toEuclidean_fromVec (Run 1 (reflectionCompile gs)
        (ShiftedSchurCoherentSignedPrep.extendState n t
          (coefficientState n t alpha (idealCoeffs n))))‖ :=
      congrArg (fun psi => ‖toEuclidean_fromVec psi‖) hr.symm
    _ = ‖toEuclidean_fromVec (ShiftedSchurCoherentSignedPrep.extendState n t
        (coefficientState n t alpha (idealCoeffs n)))‖ := word_norm gs hl _
    _ = ‖toEuclidean_fromVec (coefficientState n t alpha (idealCoeffs n))‖ :=
      ShiftedSchurCoherentSignedPrep.extendState_norm n t _
    _ = _ := coefficientState_norm n t alpha

/-- Exact norm of the independently defined ORIGINAL physical cell target,
for every complex alpha, including zero, without an old-k copy. -/
theorem idealState_norm (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ‖toEuclidean_fromVec (ShiftedSchurCellColumn.idealState n t alpha)‖=
      ‖toEuclidean_fromVec alpha‖ := by
  let gs := ShiftedSchurCellFourier.cellSteps n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1)
  have hl : reflectionLegal gs :=
    (ShiftedSchurCellFourier.cell_resources n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1)).1
  have hr := ShiftedSchurCellColumn.ideal_cell_run n t alpha
  calc
    _ = ‖toEuclidean_fromVec (Run 1 (reflectionCompile gs)
        (ShiftedSchurCoherentSignedPrep.idealState n t alpha))‖ :=
      congrArg (fun psi => ‖toEuclidean_fromVec psi‖) hr.symm
    _ = ‖toEuclidean_fromVec (ShiftedSchurCoherentSignedPrep.idealState n t alpha)‖ :=
      word_norm gs hl _
    _ = _ := signed_idealState_norm n t alpha

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurIdealIsometry
