import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

set_option autoImplicit false
open scoped BigOperators Matrix.Norms.L2Operator
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open FixedGateExecution LocalMacroCompiler PellGateParameters PellRationalSelection PellGridTable
open UPMMacroPreparation

-- Actual finite squaring data and logarithmic precision, checked by the kernel.
example : phaseData 2 0 0 = (1, 0) := by
  norm_num [phaseData, smallAngle, countedCayleyPhase, countedCayleyInit, countedCayleyPowerTwo,
    cayleyRat, squareLoop, squareGaussianRat]
example : tablePrecision 0 = 15 := by decide
example : tablePrecision 1 = 17 := by decide
example : tablePrecision 2 = 19 := by decide

-- Negative half-angle convention: the top-right entry is -1 for the q=2
-- middle-Y grid point. A transpose, conjugation, or sign reversal changes it.
private def middleIndex : Triple 1 := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

example : grid 1 middleIndex 0 1 = (-1 : ℂ) := by
  have h0 : PellAxisApproximation.gridAngle 1 0 = 0 := by
    norm_num [PellAxisApproximation.gridAngle, denominator, pair]
  have h1 : PellAxisApproximation.gridAngle 1 1 = -Real.pi := by
    norm_num [PellAxisApproximation.gridAngle, denominator, pair]
  change PellAxisApproximation.gridMesh 1 0 1 0 0 1 = _
  simp only [PellAxisApproximation.gridMesh, PellAxisApproximation.gridZ, PellAxisApproximation.gridY,
    h0, h1, qubitEulerPhase_zero, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one, Matrix.one_mul, Matrix.mul_one]
  change qubitEulerRotation (-Real.pi) (boolEquivFin2.symm 0) (boolEquivFin2.symm 1) = _
  rw [boolEquivFin2_symm_zero, boolEquivFin2_symm_one, qubitEulerRotation_ft]
  norm_num only [neg_div, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_one]

example (q : ℕ) (hq : 0 < q) (j : ℤ) (hj : |(j : ℝ)| ≤ 2 * q) (d : ℕ) :
    ‖gaussianRatComplex (phaseData q j d)‖ = 1 ∧
      ‖gaussianRatComplex (phaseData q j d) - idealPhase q j‖ ≤ 9 * ((2 : ℝ) ⁻¹) ^ d :=
  ⟨phaseData_norm q j d, phaseData_error q hq j hj d⟩

example (k : ℕ) (i : Triple k) :
    Approximates (certifiedTable k i) (grid k i) (scoreTolerance k) := certifiedTable_approximates k i

-- No grid table or grid approximation certificate is an input. Only the
-- actual target macro's rational coordinate approximation remains supplied.
example (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (η : ℂ) (hη : ‖η‖ = 1)
    (A : RationalQubit) (hA : Approximates A (schmidtGate η) (scoreTolerance (precisionIndex ζ))) :
    let k := precisionIndex ζ
    ‖selectedPhase k A (certifiedTable k)‖ = 1 ∧
      ‖oneWordMatrix (codes k A) - selectedPhase k A (certifiedTable k) • schmidtGate η‖ < (ζ : ℝ) ∧
      ((codes k A).length : ℚ) < 288 / ζ :=
  compile_precision ζ hζ hζ1 _ (schmidtGate_unitary η hη) (schmidtGate_det η hη) A hA

example {n : ℕ} (w : Fin n) (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : RationalQubit) (hA : Approximates A U (scoreTolerance (precisionIndex ζ)))
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    let k := precisionIndex ζ
    (outerProduct (Run 1 (fixedCircuit (onWire w (codes k A))) ψ) -
      outerProduct (ApplyGate (MatchingAugmentedSDP.embedOneQubit w U) ψ)).traceNorm < 2 * (ζ : ℝ) :=
  compile_wire_density w ζ hζ hζ1 U hU hdet A hA ψ hψ
