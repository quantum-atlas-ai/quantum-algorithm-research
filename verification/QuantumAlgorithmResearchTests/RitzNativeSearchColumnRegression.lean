import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellColumn
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellFactor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCellFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCoherentMagnitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurCoherentSignedPrep
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurIdealIsometry
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseContext
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhysicalColumnError
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPreparedMagnitude
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurSignedPrep
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/- CellColumnAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellColumnAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurCellColumn
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps ShiftedSchurSignedPrep.phaseSteps

-- Basis semantics of the literal whole word, with frequency k kept only in
-- the scalar coefficients and q used as the physical cell address.
example (n qw b qe s : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    let theta := ShiftedSchurPhysicalColumnError.returnedAngle n qw b qe s k l e
    Run 1 (reflectionCompile
      (ShiftedSchurSignedPrep.steps n qw b qe s ++ ShiftedSchurCellFourier.cellSteps n qw b qe s))
      (Qatlib.Foundations.PureStateMath.Ket (ShiftedSchurPhaseContext.extendedInput n qw b qe s k l e false false)) =
      ∑ q : Fin (2^n), QFTMatrix (2^n) q k •
        atCell n qw b qe s k q l e (Real.cos theta) (Real.sin theta) :=
  clean_run n qw b qe s k l e

example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖toEuclidean_fromVec
      (Run (I := Reg (width n t)) 1 (reflectionCompile (n := width n t)
        (ShiftedSchurCellFourier.steps n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
        (ShiftedSchurCoherentSignedPrep.inputState n t alpha)-
        ∑ a : ShiftedSchurCoherentMagnitude.ValidLabel n, alpha a • ∑ q : Fin (2^n), QFTMatrix (2^n) q a.val.1 •
          atCell n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) a.val.1 q a.val.2.1 a.val.2.2
            (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability n a.val.1 a.val.2.1 a.val.2.2))
            (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability
              n a.val.1 a.val.2.1 a.val.2.2)))‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ :=
  coherent_error n t alpha

#print axioms cell_column_run
#print axioms clean_run
#print axioms ideal_cell_run
#print axioms coherent_error
#print axioms ShiftedSchurCellFourier.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellColumnAudit

/- CellFactorAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellFactorAudit
open QuantumAlgorithmResearch.RitzQuantumAccess Matrix
open ShiftedSchurCellFactor
open scoped BigOperators
set_option autoImplicit false

example (N : ℕ) [NeZero N] (a : Fin N → ℂ) (ha : ∀ c, a c ≠ 0)
    (tau : ℝ) (htau : 0 < tau) :
    q1PairedCellSchur N a (tau:ℂ) =
      ∑ c, a c • ((factor (tau*(1+tau/12)/(1+tau/3))
        ((1-tau/6)^2/(2*(1+tau/3))) c)ᴴ *
        factor (tau*(1+tau/12)/(1+tau/3)) ((1-tau/6)^2/(2*(1+tau/3))) c) :=
  original_schur_gram N a ha tau htau

-- On a single periodic cell both endpoint rows survive; the edge vanishes.
example : q1PairedCellSchur 1 (fun _ => 2) 12 0 0 = (96/5:ℂ) := by
  have h := q1_paired_cell_schur_formula 1 (fun _ => (2:ℂ)) 12
    (by intro c; norm_num) (by norm_num)
  rw [h]
  norm_num [q1CoarseEndpointDiagonal,q1WeightedCellEdge,q1CellEvaluation,
    q1CellLocalEdge,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,q1Next]

-- tau=6 annihilates the third physical row, including its literal phase.
example (N : ℕ) [NeZero N] (c i : Fin N) :
    factor (6*(1+6/12)/(1+6/3)) ((1-6/6)^2/(2*(1+6/3))) c 2 i=0 := by
  have h0 : (6*(1+6/12)/(1+6/3):ℝ)=3 := by norm_num
  have h1 : ((1-6/6)^2/(2*(1+6/3)):ℝ)=0 := by norm_num
  rw [h0,h1]
  change (∑ j : Fin 2, rows 3 0 2 j*q1CellEvaluation c j i)=0
  rw [Fin.sum_univ_two]
  change -(Real.sqrt 0:ℂ)*q1CellEvaluation c 0 i+
    (Real.sqrt 0:ℂ)*q1CellEvaluation c 1 i=0
  simp

#print axioms local_gram
#print axioms endpoint_gram
#print axioms weighted_gram
#print axioms original_schur_gram
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellFactorAudit

/- CellFourierAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellFourierAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurPhaseContext ShiftedSchurCellFourier
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSignedPrep.steps ShiftedSchurSignedPrep.prepSteps ShiftedSchurSignedPrep.phaseSteps

-- Actual local QFT mapped onto the existing k wires, with original literal
-- labels replaced by physical cell q and no extra source-copy bank.
example (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) (lo hi : Bool) :
    Run 1 (reflectionCompile ((q1LSBQFTSteps m).map
      (knownWireGateMap (cellWires m qw b qe s))))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e lo hi)) =
      ∑ q : Fin (2^m), QFTMatrix (2^m) q k •
        Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s q l e lo hi) :=
  cell_clean_run m qw b qe s k l e lo hi

-- Zero longitudinal bits: no Fourier gates, one cell, unchanged real frame.
example (qw b qe s : ℕ) : cellSteps 0 qw b qe s=[] := by
  rw [cellSteps]
  rfl

#print axioms cellWires
#print axioms extendedInput_outside
#print axioms replace_original_k
#print axioms cell_clean_run
#print axioms cell_resources
#print axioms resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CellFourierAudit

/- CoherentMagnitudeAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CoherentMagnitudeAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurCoherentMagnitude
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps
  ShiftedSchurSearchPrep.prepSteps

-- The physical encoding preserves arbitrary input norm, without a normalized
-- input or nonempty-label assumption.
example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState
    {a : Fin (2^n) × Fin (2^n) × Fin 2 // q1AliasIndex (2^n) a.2.2 a.2.1 ≠ 0}) :
    ‖toEuclidean_fromVec (inputState n t alpha)‖ = ‖toEuclidean_fromVec alpha‖ :=
  inputState_norm n t alpha

-- Consume the literal paid native word, not a supplied ideal preparation.
example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState
    {a : Fin (2^n) × Fin (2^n) × Fin 2 // q1AliasIndex (2^n) a.2.2 a.2.1 ≠ 0}) :
    let I := q1NodalGreenInputWidth (2^n).size
    let C := (ShiftedSchurWeightSearch.program (2^n) (2^n).size
      (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)).nodes
    let W := ShiftedSchurSearchPrep.width I C (ShiftedSchurWeightPair.width (2*t+2*n+12)) (2*t+8)
    ‖toEuclidean_fromVec
      (Run (I := Reg W) 1 (reflectionCompile (n := W)
        (ShiftedSchurSearchPrep.steps (2^n) (2^n).size
          (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)))
        (inputState n t alpha)-coefficientState n t alpha
          (fun a => rowCoeffs
            (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability
              n a.val.1 a.val.2.1 a.val.2.2))
            (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability
              n a.val.1 a.val.2.1 a.val.2.2))))‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ :=
  coherent_magnitude_error n t alpha

#print axioms nodal_input_injective
#print axioms labelAddress_injective
#print axioms coherent_run
#print axioms coefficient_error_norm
#print axioms inputState_norm
#print axioms coherent_magnitude_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CoherentMagnitudeAudit

/- CoherentSignedPrepAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CoherentSignedPrepAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurCoherentSignedPrep
open scoped BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurWeightSearch.result Run reflectionCompile
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps

-- Arbitrary complex alpha, including zero; preserve true physical input L2.
example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState
    {a : Fin (2^n) × Fin (2^n) × Fin 2 // q1AliasIndex (2^n) a.2.2 a.2.1 ≠ 0}) :
    ‖toEuclidean_fromVec (inputState n t alpha)‖=‖toEuclidean_fromVec alpha‖ :=
  inputState_norm n t alpha

-- Literal fixed complete word and explicit original-label phased target;
-- neither target norm nor successful approximation is supplied as a premise.
example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    let qw := 2*t+2*n+12
    let b := 2*t+8
    let W := ShiftedSchurPhaseContext.actualSourceWidth n qw b b (b-1)+2+n
    ‖toEuclidean_fromVec
      (Run (I := Reg W) 1 (reflectionCompile (n := W)
        (ShiftedSchurSignedPrep.steps n qw b b (b-1))) (inputState n t alpha)-
        ∑ a : ShiftedSchurCoherentMagnitude.ValidLabel n, alpha a • ShiftedSchurSignedPrep.column n qw b b (b-1)
          a.val.1 a.val.2.1 a.val.2.2
          (Real.sqrt (ShiftedSchurPhysicalColumnError.physicalProbability
            n a.val.1 a.val.2.1 a.val.2.2))
          (Real.sqrt (1-ShiftedSchurPhysicalColumnError.physicalProbability
            n a.val.1 a.val.2.1 a.val.2.2)))‖ ≤
      (Real.sqrt 1487/128/(2:ℝ)^t)*‖toEuclidean_fromVec alpha‖ :=
  coherent_error n t alpha

#print axioms extendState_norm
#print axioms inputState_norm
#print axioms ideal_phase_run
#print axioms coherent_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.CoherentSignedPrepAudit

/- IdealIsometryAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.IdealIsometryAudit
set_option autoImplicit false

example (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ShiftedSchurCoherentMagnitude.ValidLabel n)) :
    ‖toEuclidean_fromVec (ShiftedSchurCellColumn.idealState n t alpha)‖ =
      ‖toEuclidean_fromVec alpha‖ :=
  ShiftedSchurIdealIsometry.idealState_norm n t alpha

example (n t : ℕ) :
    ‖toEuclidean_fromVec (ShiftedSchurCellColumn.idealState n t 0)‖ = 0 := by
  rw [ShiftedSchurIdealIsometry.idealState_norm]
  change ‖(0 : EuclideanSpace ℂ (ShiftedSchurCoherentMagnitude.ValidLabel n))‖ = 0
  exact norm_zero

#print axioms ShiftedSchurIdealIsometry.ideal_row_norm_sq
#print axioms ShiftedSchurIdealIsometry.coefficientState_norm
#print axioms ShiftedSchurIdealIsometry.signed_idealState_norm
#print axioms ShiftedSchurIdealIsometry.idealState_norm
end QuantumAlgorithmResearch.RitzQuantumAccess.IdealIsometryAudit

/- PhaseContextAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.PhaseContextAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurPhaseContext
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram

-- Original literal k and ALL four row tags; no supplied correct phase,
-- readback, copy promise, or zero-transverse restriction.
example (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) (b0 b1 : Bool) :
    let Z := extendedInput m qw b qe s k l e b0 b1
    let w := Complex.exp (((Real.pi/(2:ℝ)^m*(k.val:ℝ) : ℝ) : ℂ)*Complex.I)
    Run 1 (reflectionCompile ((q1ShiftedSchurPhaseSteps m).map
      (knownWireGateMap (actualPhaseWires m qw b qe s)))) (Qatlib.Foundations.PureStateMath.Ket Z) =
      (if b1 then Complex.I*w else if b0 then w^2 else 1) • Qatlib.Foundations.PureStateMath.Ket Z :=
  actual_phase_clean_run m qw b qe s k l e b0 b1

-- The m=0 layout has no copy wires and remains legal. A high row tag
-- still receives the literal i factor, rather than dropping global phase.
example (qw b qe s : ℕ) (e : Fin 2) :
    let Z := extendedInput 0 qw b qe s 0 0 e false true
    Run 1 (reflectionCompile ((q1ShiftedSchurPhaseSteps 0).map
      (knownWireGateMap (actualPhaseWires 0 qw b qe s)))) (Qatlib.Foundations.PureStateMath.Ket Z) =
      Complex.I • Qatlib.Foundations.PureStateMath.Ket Z := by
  have h := actual_phase_clean_run 0 qw b qe s 0 0 e false true
  simpa only [Fin.val_zero,Nat.cast_zero,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,mul_one,ite_true] using h

#print axioms context_clean_run
#print axioms phaseWires
#print axioms lowK_value
#print axioms actual_phase_readback
#print axioms actual_phase_clean_run
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.PhaseContextAudit

/- RootColumnAxiomAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.RootColumnAxiomAudit
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootAccuracy.actual_decoded_run
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurRootAccuracy.actual_lower_square_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurColumnStability.root_column_sq_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhysicalColumnError.actual_physical_probability_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhysicalColumnError.actual_dyadic_probability_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPhysicalColumnError.actual_scalar_column_error
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPreparedMagnitude.column_diff_norm_sq
#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurPreparedMagnitude.clean_magnitude_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.RootColumnAxiomAudit

/- SignedPrepAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.SignedPrepAudit
open Matrix
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurPhaseContext
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps

-- Consume the literal concatenated physical word, including both source
-- executions inside PREP, without a supplied phase/preparation promise.
example (m qw b qe s : ℕ) (k l : Fin (2^m)) (e : Fin 2) :
    let theta := ShiftedSchurPhysicalColumnError.returnedAngle m qw b qe s k l e
    Run 1 (reflectionCompile
      (((ShiftedSchurSearchPrep.steps (N := 2^m) (n := Nat.size (2^m))
          (qw := qw) (b := b) (qe := qe) (s := s)).map
            (knownWireGateMap (oldPrefix (actualSourceWidth m qw b qe s) m))) ++
        (q1ShiftedSchurPhaseSteps m).map (knownWireGateMap (actualPhaseWires m qw b qe s))))
      (Qatlib.Foundations.PureStateMath.Ket (extendedInput m qw b qe s k l e false false)) =
      ShiftedSchurSignedPrep.column m qw b qe s k l e (Real.cos theta) (Real.sin theta) :=
  ShiftedSchurSignedPrep.clean_run m qw b qe s k l e

example (m qw b qe s : ℕ) :
    let p := ShiftedSchurWeightSearch.program (2^m) (2^m).size qw b qe s
    let L := (booleanDAGSteps p.graph p.output).length
    reflectionLegal (ShiftedSchurSignedPrep.steps m qw b qe s) ∧
      (ShiftedSchurSignedPrep.steps m qw b qe s).length=2*L+6*b+12*m+11 ∧
      QueryCount (reflectionCompile (ShiftedSchurSignedPrep.steps m qw b qe s))=0 ∧
      GateCount (reflectionCompile (ShiftedSchurSignedPrep.steps m qw b qe s))=2*L+6*b+12*m+11 ∧
      reflectionProgramMatrix (ShiftedSchurSignedPrep.steps m qw b qe s) ∈
        Matrix.unitaryGroup (Reg (actualSourceWidth m qw b qe s+2+m)) ℂ :=
  ShiftedSchurSignedPrep.resources m qw b qe s

#print axioms ShiftedSchurSignedPrep.prep_clean_run
#print axioms ShiftedSchurSignedPrep.phase_column_run
#print axioms ShiftedSchurSignedPrep.clean_run
#print axioms ShiftedSchurSignedPrep.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.SignedPrepAudit
