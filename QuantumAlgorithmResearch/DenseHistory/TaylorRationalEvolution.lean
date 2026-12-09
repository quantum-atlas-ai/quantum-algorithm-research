import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteEvolution
import QuantumAlgorithmResearch.DenseHistory.TaylorNativeSegments
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Automatic finite data for a supplied controlled Hamiltonian source whose
actual normalization is the given positive rational. Equal endpoints are
genuine input data, rather than an assumed approximation to an unknown real.
The output is the same repeated finite word; all source and workspace costs
remain paid. This does not construct the supplied controlled source. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorRationalEvolution

open Matrix
open TaylorPrefixMasses TaylorStageAction TaylorRoutedStage TaylorReferenceLCU
open TaylorFrameReflection TaylorCoherentOAA
open scoped Classical Matrix.Norms.L2Operator

def repetitions (α T : ℚ) : ℕ := TaylorNativeSegments.count α T

def precision (α T : ℚ) (s : ℕ) : ℕ :=
  TaylorFiniteEvolution.jointPrecision s (repetitions α T)

def truncation (α T : ℚ) (s : ℕ) : ℕ := TaylorFinitePrecision.truncation (precision α T s)

def table (α T : ℚ) (s : ℕ) : List ℕ :=
  TaylorFiniteEvolution.table α α T s (repetitions α T)

def instructions (α T : ℚ) (s a n : ℕ) (seed : Reg a) :
    List (TaylorQueryInstructions.Instruction (extendedWidth (width (table α T s))
      (truncation α T s) a n)) :=
  TaylorFiniteEvolution.instructions α α T s (repetitions α T) a n seed

/-- The actual natural segment producer makes every finite check succeed;
no caller-supplied circuit, rounding, or parameter-selection law is an input. -/
theorem finite_check (α T : ℚ) (s : ℕ) (hα : 0≤α) :
    TaylorFiniteEvolution.inputOK α α T s (repetitions α T)=true :=
  (TaylorFiniteEvolution.inputOK_iff α α T s (repetitions α T)).mpr
    ⟨TaylorNativeSegments.count_pos α T,
      TaylorNativeSegments.segment_finiteCheck α T hα (precision α T s)⟩

theorem instructions_legal (α T : ℚ) (s a n : ℕ) (seed : Reg a) :
    TaylorQueryInstructions.Legal (instructions α T s a n seed) :=
  TaylorFiniteEvolution.instructions_legal α α T s (repetitions α T) a n seed

theorem compiled_queries (α T : ℚ) (s a n : ℕ) (seed : Reg a) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions α T s a n seed))=
      3*repetitions α T*truncation α T s :=
  (TaylorFiniteEvolution.compiled_resources α α T s (repetitions α T) a n seed).1

theorem repetitions_bounds (α T : ℚ) (hα : 0≤α) :
    2*α*abs T≤(repetitions α T:ℚ) ∧
      (repetitions α T:ℚ)≤2*α*abs T+1 :=
  TaylorNativeSegments.count_bounds α T hα

set_option maxHeartbeats 800000 in
/-- Fully chosen finite parameters for the original total rational time and
requested precision. The actual rational normalization, original Hermitian
H, and original paid controlled/inverse access contract are preserved. -/
theorem actual_hamiltonian_consumer (α T : ℚ) (s a n : ℕ) (hα : 0<α)
    (H : Matrix (Reg n) (Reg n) ℂ) (hH : H.IsHermitian) (hHnorm : ‖H‖≤(α:ℝ))
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ)
    (Qsrc : Matrix (Physical (width (table α T s)) (truncation α T s) a n)
      (Physical (width (table α T s)) (truncation α T s) a n) ℂ)
    (hsrc : ∀ hK : 0<truncation α T s,
      Qsrc=portOracle (width (table α T s)) (truncation α T s) a n ⟨0,hK⟩ V)
    (seed : Reg a)
    (hcorner : compress (encodingFiber seed) V (encodingFiber seed)=((α:ℝ):ℂ)⁻¹ • H)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Reg n)) :
    ‖toEuclidean_fromVec
      (evaluate (source (width (table α T s)) (truncation α T s) a n Qsrc)
          (TaylorQueryInstructions.compile (instructions α T s a n seed)) *ᵥ
          (scratchFrame (width (table α T s)) (truncation α T s) a n *ᵥ
            (initialFrame (table α T s) (truncation α T s) a n seed *ᵥ ψ)) -
        scratchFrame (width (table α T s)) (truncation α T s) a n *ᵥ
          (initialFrame (table α T s) (truncation α T s) a n seed *ᵥ
            (hamiltonianEvolution H (T:ℝ) *ᵥ ψ)))‖ ≤
      (1/(2:ℝ)^s)*‖toEuclidean_fromVec ψ‖ := by
  have hαreal : (0:ℝ)<(α:ℝ) := by exact_mod_cast hα
  exact TaylorFiniteEvolution.actual_hamiltonian_consumer α α T s (repetitions α T) a n
    (finite_check α T s hα.le) H hH (α:ℝ) hαreal hHnorm le_rfl le_rfl
    V hV Qsrc hsrc seed hcorner ψ

end QuantumAlgorithmResearch.DenseHistory.TaylorRationalEvolution
