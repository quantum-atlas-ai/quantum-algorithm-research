import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentCircuitLower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Original CP programs consumed through their actual fine Kraus compiler. -/

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentCircuitRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d : ℕ} (P : InstrumentCircuit d) (hP : instrumentCircuitWellFormed P) :
    variableKrausWellFormed (compileInstrumentCircuit P) :=
  compileInstrumentCircuit_wellFormed P hP

example {d : ℕ} (O : Operator d) (P : InstrumentCircuit d) (rho : Operator d)
    (F : Bool → ℕ → ℕ → ℕ → List (ℕ × ℕ) → (Operator d →ₗ[ℂ] ℂ)) :
    ((instrumentCircuitMixedTraces O P rho).map fun t =>
      F t.accepted t.queries t.gates t.measurements t.outcomes t.state).sum =
      instrumentCircuitFold O P F rho := instrumentCircuit_statistic_fold O P rho F

example {d : ℕ} (O : Operator d) (P : InstrumentCircuit d) (rho : Operator d)
    (F : Bool → ℕ → ℕ → ℕ → List (ℕ × ℕ) → (Operator d →ₗ[ℂ] ℂ)) :
    ((variableKrausMixedTraces O (compileInstrumentCircuit P) rho).map fun t =>
      F t.accepted t.queries t.gates t.measurements
        (restoreInstrumentRecord P t.outcomes) t.state).sum =
    ((instrumentCircuitMixedTraces O P rho).map fun t =>
      F t.accepted t.queries t.gates t.measurements t.outcomes t.state).sum :=
  instrumentCircuit_compile_statistic O P rho F

example {d : ℕ} (O : Operator d) (P : InstrumentCircuit d) (rho : Operator d)
    (E : Bool → List (ℕ × ℕ) → Bool) :
    variableKrausEventMass O (compileInstrumentCircuit P) rho
      (fun b rec => E b (restoreInstrumentRecord P rec)) =
    instrumentCircuitEventMass O P rho E := instrumentCircuit_compile_event O P rho E

example {d : ℕ} (O : Operator d) (P : InstrumentCircuit d) (rho : Operator d) :
    variableKrausExpectedQueries O (compileInstrumentCircuit P) rho =
      instrumentCircuitExpectedQueries O P rho := instrumentCircuit_compile_expected O P rho

-- The original lower endpoint: no supplied Kraus matrices or completeness evidence.
example {d r : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (P : Fin r → InstrumentCircuit (d*k))
    (hP : ∀ j, instrumentCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ ∑ j, p.prob j * instrumentCircuitEventMass (amplitudeOracleLift k U)
        (P j) (rho j) (fun _ rec => decide
          (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (∑ j, p.prob j * instrumentCircuitExpectedQueries
        (amplitudeOracleLift k U) (P j) (rho j)) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  instrument_circuit_expected_combined_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb
    he hew v hv k p P hP rho hrho decode hsuccess Q hQ

def p0 : Operator 2 := !![1,0;0,0]
def p1 : Operator 2 := !![0,0;0,1]
def xGate : Operator 2 := !![0,1;1,0]

example : IsDensityOperator p0 := by
  constructor
  · have h : p0 = outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [p0, outerProduct, Qatlib.Foundations.PureStateMath.Ket]
    rw [h]
    exact outerProduct_posSemidef _
  · norm_num [p0, Matrix.trace, Fin.sum_univ_two]

example : xGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [xGate, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, vecHead, vecTail]

noncomputable def partialK (a : Fin 3) : Operator 2 :=
  ![p0, (3/5 : ℂ) • p1, (4/5 : ℂ) • p1] a

@[simp] lemma partialK_zero : partialK 0 = p0 := rfl
@[simp] lemma partialK_one : partialK 1 = (3/5 : ℂ) • p1 := rfl
@[simp] lemma partialK_two : partialK 2 = (4/5 : ℂ) • p1 := rfl

lemma partialK_complete : ∑ a, (partialK a).conjTranspose * partialK a = 1 := by
  rw [Fin.sum_univ_three]
  simp only [partialK_zero, partialK_one, partialK_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [p0, p1, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul, vecHead, vecTail,
      Fin.sum_univ_two, Matrix.one_apply, map_ofNat]

noncomputable def partialInstrument : Instrument (Fin 2) 2 2 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus partialK partialK_complete).coarsen
    (![0,0,1] : Fin 3 → Fin 2)

lemma partialInstrument_zero (A : Operator 2) :
    partialInstrument.branch 0 A = !![A 0 0, 0; 0, (9/25 : ℂ)*A 1 1] := by
  change (∑ a : Fin 3 with (![0,0,1] a : Fin 2) = 0,
    conjBranch (partialK a)) A = _
  rw [Finset.sum_filter, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialK, p0, p1, conjBranch_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul, cons_val_two, vecHead, vecTail,
      Fin.sum_univ_two, map_ofNat]
  all_goals ring

lemma partialInstrument_one (A : Operator 2) :
    partialInstrument.branch 1 A = !![0, 0; 0, (16/25 : ℂ)*A 1 1] := by
  change (∑ a : Fin 3 with (![0,0,1] a : Fin 2) = 1,
    conjBranch (partialK a)) A = _
  rw [Finset.sum_filter, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [partialK, p0, p1, conjBranch_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul, cons_val_two, vecHead, vecTail,
      Fin.sum_univ_two, map_ofNat]
  all_goals ring

noncomputable def stoppingFor {d : ℕ} (I : Instrument (Fin 2) d d) : InstrumentCircuit d :=
  .step .query (.instrument 2 I
    (fun o => if o = 0 then .halt true else .step .query (.halt false)))

noncomputable def stoppingProgram : InstrumentCircuit 2 := stoppingFor partialInstrument

example : instrumentCircuitWellFormed stoppingProgram := by
  intro o
  by_cases h : o = 0 <;> simp [instrumentCircuitWellFormed, h]

lemma native_I_expected : instrumentCircuitExpectedQueries 1 stoppingProgram p0 = 1 := by
  norm_num [instrumentCircuitExpectedQueries, stoppingProgram, stoppingFor, instrumentCircuitMixedTraces,
    List.ofFn_succ, partialInstrument_zero, partialInstrument_one, mixedMass,
    conjBranch_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
    Matrix.trace, Fin.sum_univ_two, Matrix.one_apply, p0, vecHead, vecTail, map_ofNat]

lemma native_X_expected : instrumentCircuitExpectedQueries xGate stoppingProgram p0 = 41/25 := by
  norm_num [instrumentCircuitExpectedQueries, stoppingProgram, stoppingFor, instrumentCircuitMixedTraces,
    List.ofFn_succ, partialInstrument_zero, partialInstrument_one, mixedMass,
    conjBranch_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
    Matrix.trace, Fin.sum_univ_two, xGate, p0, vecHead, vecTail, map_ofNat]

example : ((instrumentCircuitMixedTraces 1 stoppingProgram p0).map
    (fun t => t.queries)) = [1,2] := by
  simp [stoppingProgram, stoppingFor, instrumentCircuitMixedTraces, List.ofFn_succ]

example : variableKrausExpectedQueries 1 (compileInstrumentCircuit stoppingProgram) p0 = 1 := by
  rw [instrumentCircuit_compile_expected, native_I_expected]

example : variableKrausExpectedQueries xGate (compileInstrumentCircuit stoppingProgram) p0 =
    41/25 := by rw [instrumentCircuit_compile_expected, native_X_expected]

example : variableKrausEventMass xGate (compileInstrumentCircuit stoppingProgram) p0
    (fun _ rec => decide (restoreInstrumentRecord stoppingProgram rec = [(2,1)])) =
      16/25 := by
  rw [instrumentCircuit_compile_event xGate stoppingProgram p0
    (fun _ rec => decide (rec = [(2,1)]))]
  norm_num [instrumentCircuitEventMass, stoppingProgram, stoppingFor, instrumentCircuitMixedTraces,
    List.ofFn_succ, partialInstrument_zero, partialInstrument_one, mixedMass,
    conjBranch_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
    Matrix.trace, Fin.sum_univ_two, xGate, p0, vecHead, vecTail, map_ofNat]

-- A terminal matrix entry is complex-linear; trace alone would miss this test.
def entry01 : Operator 2 →ₗ[ℂ] ℂ where
  toFun A := A 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawOffDiagonal : Operator 2 := !![0, Complex.I; 0,0]

noncomputable def dephasingProgram : InstrumentCircuit 2 :=
  .instrument 2 partialInstrument (fun _ => .halt true)

example : ((variableKrausMixedTraces 1 (compileInstrumentCircuit dephasingProgram)
    rawOffDiagonal).map fun t =>
      (fun _ _ _ _ _ => entry01 : InstrumentPayoff 2)
        t.accepted t.queries t.gates t.measurements
        (restoreInstrumentRecord dephasingProgram t.outcomes) t.state).sum = 0 := by
  rw [instrumentCircuit_compile_statistic 1 dephasingProgram rawOffDiagonal
    (fun _ _ _ _ _ => entry01)]
  norm_num [dephasingProgram, instrumentCircuitMixedTraces, List.ofFn_succ,
    partialInstrument_zero, partialInstrument_one, entry01, rawOffDiagonal]

example : (conjBranch (partialK 0 + partialK 1) rawOffDiagonal) 0 1 =
    (3/5 : ℂ) * Complex.I ∧ partialInstrument.branch 0 rawOffDiagonal = 0 := by
  constructor
  · norm_num [partialK, p0, p1, rawOffDiagonal, conjBranch_apply, Matrix.mul_apply,
      Matrix.vecMul, Matrix.conjTranspose_apply, Fin.sum_univ_two, vecHead, vecTail,
      map_ofNat, Complex.ext_iff]
  · rw [partialInstrument_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rawOffDiagonal]

-- Vanishing at zero does not suffice for merging the hidden Kraus branches.
example : ((Matrix.trace (0 : Operator 2)).re)^2 = 0 ∧
    ((Matrix.trace (partialInstrument.branch 0 (1 : Operator 2))).re)^2 = 1156/625 ∧
    ((Matrix.trace (conjBranch (partialK 0) (1 : Operator 2))).re)^2 +
      ((Matrix.trace (conjBranch (partialK 1) (1 : Operator 2))).re)^2 = 706/625 ∧
    (1156/625 : ℝ) ≠ 706/625 := by
  norm_num [partialInstrument_zero, partialK, p0, p1, conjBranch_apply, Matrix.trace,
    Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply, vecHead, vecTail, map_ofNat]

noncomputable def identityInstrument : Instrument (Fin 1) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (fun _ => (1 : Operator 2)) (by simp)

-- The first original report chooses a different second instrument arity.
noncomputable def twoProgram : InstrumentCircuit 2 :=
  .instrument 2 partialInstrument (fun o => if o = 0 then
    .instrument 1 identityInstrument (fun _ => .halt true)
    else .instrument 2 partialInstrument (fun a => .halt (a == 0)))

example : variableKrausEventMass 1 (compileInstrumentCircuit twoProgram) p1
    (fun _ rec => decide (restoreInstrumentRecord twoProgram rec = [(2,1),(2,0)])) =
      144/625 := by
  rw [instrumentCircuit_compile_event 1 twoProgram p1
    (fun _ rec => decide (rec = [(2,1),(2,0)]))]
  norm_num [instrumentCircuitEventMass, twoProgram, instrumentCircuitMixedTraces,
    List.ofFn_succ, partialInstrument_zero, partialInstrument_one, identityInstrument,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, mixedMass, conjBranch_apply, Matrix.trace, p1,
    Matrix.one_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, vecHead, vecTail, map_ofNat]

example : variableKrausEventMass 1 (compileInstrumentCircuit twoProgram) p1
    (fun _ rec => decide (restoreInstrumentRecord twoProgram rec = [(2,0),(1,0)])) =
      9/25 := by
  rw [instrumentCircuit_compile_event 1 twoProgram p1
    (fun _ rec => decide (rec = [(2,0),(1,0)]))]
  norm_num [instrumentCircuitEventMass, twoProgram, instrumentCircuitMixedTraces,
    List.ofFn_succ, partialInstrument_zero, partialInstrument_one, identityInstrument,
    Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, mixedMass, conjBranch_apply, Matrix.trace, p1,
    Matrix.one_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, vecHead, vecTail, map_ofNat]

-- Zero dimension deliberately separates syntax from weighted statistics.
noncomputable def zeroInstrument : Instrument (Fin 1) 0 0 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (fun _ => (0 : Operator 0)) (by ext i; exact Fin.elim0 i)

noncomputable def zeroProgram : InstrumentCircuit 0 :=
  .instrument 1 zeroInstrument (fun _ => .step .query (.halt true))

example : (instrumentCircuitMixedTraces 0 zeroProgram 0).length = 1 ∧
    (variableKrausMixedTraces 0 (compileInstrumentCircuit zeroProgram) 0).length = 0 ∧
    instrumentCircuitExpectedQueries 0 zeroProgram 0 = 0 ∧
    variableKrausExpectedQueries 0 (compileInstrumentCircuit zeroProgram) 0 = 0 := by
  norm_num [zeroProgram, instrumentCircuitMixedTraces, compileInstrumentCircuit,
    variableKrausMixedTraces, List.ofFn_succ, instrumentCircuitExpectedQueries,
    variableKrausExpectedQueries, mixedMass, Matrix.trace]

example : restoreInstrumentRecord zeroProgram [(0,0)] = [] := by
  simp [restoreInstrumentRecord, zeroProgram]

noncomputable def emptyProgram : InstrumentCircuit 0 :=
  .instrument 0 projectiveInstrument (fun o => Fin.elim0 o)

example : instrumentCircuitEventMass 0 emptyProgram 0 (fun _ _ => true) = 0 ∧
    variableKrausEventMass 0 (compileInstrumentCircuit emptyProgram) 0
      (fun _ _ => true) = 0 := by
  simp [emptyProgram, instrumentCircuitEventMass, instrumentCircuitMixedTraces,
    variableKrausEventMass, variableKrausMixedTraces, compileInstrumentCircuit]

lemma stoppingFor_I_expected {d : ℕ} (I : Instrument (Fin 2) d d) (rho : Operator d) :
    instrumentCircuitExpectedQueries 1 (stoppingFor I) rho =
      (Matrix.trace rho).re + (Matrix.trace (I.branch 1 rho)).re := by
  have ht := congrArg Complex.re (I.total rho)
  simp only [Fin.sum_univ_two, Matrix.trace_add, Complex.add_re] at ht
  have hrun : instrumentCircuitExpectedQueries 1 (stoppingFor I) rho =
      (Matrix.trace (I.branch 0 rho)).re + (Matrix.trace (I.branch 1 rho)).re * 2 := by
    simp [instrumentCircuitExpectedQueries, stoppingFor, instrumentCircuitMixedTraces,
      List.ofFn_succ, mixedMass]
  rw [hrun]
  calc
    _ = ((Matrix.trace (I.branch 0 rho)).re +
        (Matrix.trace (I.branch 1 rho)).re) + (Matrix.trace (I.branch 1 rho)).re := by ring
    _ = _ := by rw [ht]

-- A genuine entangled input on a fixed joint register of dimension four.
noncomputable def jointK (a : Fin 3) : Operator 4 :=
  ![Matrix.diagonal ![1,1,0,0], Matrix.diagonal ![0,0,3/5,3/5],
    Matrix.diagonal ![0,0,4/5,4/5]] a

lemma jointK_complete : ∑ a, (jointK a).conjTranspose * jointK a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, jointK, cons_val_two, cons_val_three, vecHead, vecTail,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
      map_ofNat]

noncomputable def jointInstrument : Instrument (Fin 2) 4 4 :=
  (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus jointK jointK_complete).coarsen (![0,0,1] : Fin 3 → Fin 2)

lemma jointInstrument_one (A : Operator 4) :
    jointInstrument.branch 1 A = conjBranch (jointK 2) A := by
  change (∑ a : Fin 3 with (![0,0,1] a : Fin 2) = 1,
    conjBranch (jointK a)) A = _
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [cons_val_two, vecHead, vecTail]

noncomputable def bell4 : Fin 4 → ℂ := ![3/5,0,0,4/5*Complex.I]

noncomputable def jointRho : Operator 4 := outerProduct bell4

example : IsDensityOperator jointRho := by
  constructor
  · exact outerProduct_posSemidef bell4
  · norm_num [jointRho, outerProduct, bell4, Matrix.trace, Fin.sum_univ_succ,
      cons_val_two, cons_val_three, vecHead, vecTail, map_ofNat, Complex.ext_iff]

example : bell4 (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) *
      bell4 (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) ≠
    bell4 (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) *
      bell4 (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) := by
  norm_num [bell4, finProdFinEquiv, cons_val_two, cons_val_three,
    vecHead, vecTail, Complex.ext_iff]

lemma lifted_identity : amplitudeOracleLift 2 (1 : Operator 2) = 1 := by
  rw [amplitudeOracleLift, tensorGate_one]
  ext i j
  simp [relabelGate, Matrix.one_apply]

example : variableKrausExpectedQueries (amplitudeOracleLift 2 (1 : Operator 2))
    (compileInstrumentCircuit (stoppingFor jointInstrument)) jointRho = 881/625 := by
  rw [lifted_identity, instrumentCircuit_compile_expected, stoppingFor_I_expected,
    jointInstrument_one]
  norm_num [jointRho, outerProduct, bell4, jointK, conjBranch_apply, Matrix.trace,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Fin.sum_univ_succ, cons_val_two, cons_val_three, vecHead, vecTail, map_ofNat,
    Complex.ext_iff]

#print axioms Qatlib.Concepts.Execution.CircuitCompile.instrumentCircuit_compile_statistic
#print axioms Qatlib.Concepts.Execution.CircuitCompile.instrumentCircuit_compile_event
#print axioms Qatlib.Concepts.Execution.CircuitCompile.instrumentCircuit_compile_expected
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.instrument_circuit_expected_combined_lower

end Qatlib.Tests.InstrumentCircuitRegression
