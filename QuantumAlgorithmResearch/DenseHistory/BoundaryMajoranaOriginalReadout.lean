import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaODEAccuracy
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPreparedReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Original full-chain integral readout from the actual finite input arrays,
time, tolerance, and a supplied paid preparation word on data/purifier.
The same ODEData.tailInput and its actual produced array feed the finite
measurement compiler and generated normalization. The whole physical word
starts at the complete zero seed, preserves the arbitrary purifier as a
spectator during the data word, and charges every Pprep and readout tag.

The eps/8 finite-readout error and eps/16 original-integral array error add
once, giving 3eps/16 for the generated-normalization times the actual signed
wire-zero Born mean. The density is the marginal of this same paid Pprep;
there is no caller ODE-success, input-error, integral-value or readout law.
This is a mean/bias result, not a sampling, AE, bit-runtime or fixed-alphabet
compilation theorem. Positive-spin consumers construct a real wire zero;
the original empty-chain T*I expectation is proved separately.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaOriginalReadout

open Matrix TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open PauliClockSignalExpectation
open scoped Classical Matrix.Norms.L2Operator ComplexOrder

/-- Same actual produced array, same generated measurement precision. -/
def instructions {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : List (Instruction (n x+e)) :=
  BoundaryMajoranaPreparedReadout.instructions (BoundaryMajoranaODEData.tailInput x T eps)
    eps hn Pprep

def normalization (x : Input) (T eps : ℚ) : ℚ :=
  BoundaryMajoranaPrecision.upper (BoundaryMajoranaODEData.tailInput x T eps).v eps

def event (x : Input) (e : ℕ) (hn : 0<n x) (c : Bool) : Finset (Reg (n x+e)) :=
  BoundaryMajoranaPreparedReadout.event (n x) e hn c

noncomputable def output {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : QState (Reg (n x+e)) :=
  BoundaryMajoranaPreparedReadout.output (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep

noncomputable def probability {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (c : Bool) : ℝ :=
  MeasureProb (output x T eps hn Pprep) (event x e hn c)

noncomputable def mean {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  probability x T eps hn Pprep false-probability x T eps hn Pprep true

noncomputable def scaledMean {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  (normalization x T eps:ℝ)*mean x T eps hn Pprep

noncomputable def originalIntegral (x : Input) (T : ℚ) :
    Matrix (Reg (n x)) (Reg (n x)) ℂ :=
  (FilteredEvolution.hamiltonianDynamics
    (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
    (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).timeIntegral
      (T:ℝ) (PaidLocalY.localTarget (n x))

noncomputable def targetMean {e : ℕ} (x : Input) (T : ℚ)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  (Matrix.trace (rhoPrep Pprep*originalIntegral x T)).re

noncomputable def arrayMean {e : ℕ} (x : Input) (T eps : ℚ)
    (Pprep : List (Instruction (n x+e))) : ℝ :=
  BoundaryMajoranaPreparedReadout.targetMean (BoundaryMajoranaODEData.tailInput x T eps) Pprep

theorem normalization_nonneg (x : Input) (T eps : ℚ) : 0≤normalization x T eps :=
  BoundaryMajoranaPrecision.upper_nonneg _ eps

theorem instructions_legal {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps hn Pprep).map interpret) :=
  BoundaryMajoranaPreparedReadout.instructions_legal
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

theorem instructions_unitary {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (instructions x T eps hn Pprep)∈Matrix.unitaryGroup (Reg (n x+e)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal x T eps hn Pprep hP)

theorem output_execution {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    Run 1 (reflectionCompile ((instructions x T eps hn Pprep).map interpret))
      (Ket (ZeroStr (n x+e)))=output x T eps hn Pprep :=
  BoundaryMajoranaPreparedReadout.output_execution
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep

theorem output_normalized {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    Normalized (output x T eps hn Pprep) :=
  BoundaryMajoranaPreparedReadout.output_normalized
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

theorem probability_sum {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    probability x T eps hn Pprep false+probability x T eps hn Pprep true=1 :=
  BoundaryMajoranaPreparedReadout.probability_sum
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

theorem probability_false {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    probability x T eps hn Pprep false=(1+mean x T eps hn Pprep)/2 :=
  BoundaryMajoranaPreparedReadout.probability_false
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

theorem array_readout_error {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    |scaledMean x T eps hn Pprep-arrayMean x T eps Pprep|≤(eps:ℝ)/8 :=
  BoundaryMajoranaPreparedReadout.scaledMean_error
    (BoundaryMajoranaODEData.tailInput x T eps) eps heps hn Pprep hP

private theorem same_preparation_density_error {m e : ℕ}
    (Pprep : List (Instruction (m+e))) (hP : reflectionLegal (Pprep.map interpret))
    (A B : Matrix (Reg m) (Reg m) ℂ) :
    |(Matrix.trace (rhoPrep Pprep*A)).re-(Matrix.trace (rhoPrep Pprep*B)).re|≤‖A-B‖ := by
  have hh := FilteredEvolution.density_readout_error A B (rhoPrep Pprep)
    (rhoPrep_positive Pprep) (rhoPrep_trace Pprep hP)
  rw [Matrix.trace_mul_comm A (rhoPrep Pprep),Matrix.trace_mul_comm B (rhoPrep Pprep)] at hh
  exact hh

/-- Actual array error transported through the density of this same paid
preparation. The complete original fullH/Y0 integral is the reference. -/
theorem array_original_error {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    |arrayMean x T eps Pprep-targetMean x T Pprep|≤(eps:ℝ)/16 := by
  have hh := same_preparation_density_error Pprep hP
    (BoundaryMajoranaLinear.observable (BoundaryMajoranaArrayNorm.arrayCoefficients
      (BoundaryMajoranaODEData.tailInput x T eps))) (originalIntegral x T)
  have hb := BoundaryMajoranaODEAccuracy.observable_integral_error x T eps heps hn
  exact hh.trans hb

/-- Original-input endpoint: only positive tolerance, positive spin count,
and actual Pprep legality remain. No ODE/readout/value success law is input. -/
theorem scaledMean_error {e : ℕ} (x : Input) (T eps : ℚ)
    (heps : 0<eps) (hn : 0<n x) (Pprep : List (Instruction (n x+e)))
    (hP : reflectionLegal (Pprep.map interpret)) :
    |scaledMean x T eps hn Pprep-targetMean x T Pprep|≤3*(eps:ℝ)/16 := by
  have hr := array_readout_error x T eps heps hn Pprep hP
  have ha := array_original_error x T eps heps hn Pprep hP
  calc
    _ ≤ |scaledMean x T eps hn Pprep-arrayMean x T eps Pprep|+
        |arrayMean x T eps Pprep-targetMean x T Pprep| := abs_sub_le _ _ _
    _ ≤ (eps:ℝ)/8+(eps:ℝ)/16 := add_le_add hr ha
    _ = 3*(eps:ℝ)/16 := by ring

theorem instructions_length {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) :
    (instructions x T eps hn Pprep).length=Pprep.length+(14*n x-2) :=
  BoundaryMajoranaPreparedReadout.instructions_length
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep

theorem resources {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    reflectionLegal ((instructions x T eps hn Pprep).map interpret) ∧
      QueryCount (reflectionCompile ((instructions x T eps hn Pprep).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x T eps hn Pprep).map interpret))=
        Pprep.length+(14*n x-2) ∧
      reflectionLegal ((wordAdjoint (instructions x T eps hn Pprep)).map interpret) ∧
      (wordAdjoint (instructions x T eps hn Pprep)).length=Pprep.length+(14*n x-2) ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions x T eps hn Pprep)).map interpret))=
        Pprep.length+(14*n x-2) :=
  BoundaryMajoranaPreparedReadout.resources
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

theorem inverse_matrix {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0<n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    matrix (wordAdjoint (instructions x T eps hn Pprep))=(matrix (instructions x T eps hn Pprep))ᴴ :=
  BoundaryMajoranaPreparedReadout.inverse_matrix
    (BoundaryMajoranaODEData.tailInput x T eps) eps hn Pprep hP

/-- Empty-chain original integral expectation is T for the same legal paid
purification. This uses actual T*I and trace one, without any Fin 0 wire. -/
theorem zero_chain_integral_expectation {e : ℕ} (h J : ℕ → ℝ) (T : ℝ)
    (Pprep : List (Instruction (0+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (Matrix.trace (rhoPrep Pprep*
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full 0 h J)
        (FilteredEvolution.PauliChain.full_hermitian 0 h J)).timeIntegral T
          (PaidLocalY.localTarget 0))).re=T := by
  rw [BoundaryMajoranaIntegral.zero_boundary_timeIntegral,Matrix.mul_smul,
    Matrix.mul_one,Matrix.trace_smul,rhoPrep_trace Pprep hP]
  simp

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaOriginalReadout
