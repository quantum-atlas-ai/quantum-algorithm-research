import QuantumAlgorithmResearch.DenseHistory.PaidAEProgram
import QuantumAlgorithmResearch.DenseHistory.RationalClockParameters
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
Finite precision choices for the already emitted common-frame AE program.
The producer reads only the actual local-QFT list length, its CP count,
the actual A-word rotation count, and the natural counter width. It reads
no matrix, decoder precision, real parameter, or successful access law.

The complete errorBudget is bounded by 1/64: controlled A spends 1/128,
the two numerical CP approximations spend 1/256, and the two Fourier
coefficient truncations spend 1/256. Zero counts and h=0 are retained;
the zero-counter program still executes its actual unconditional A word.
No BHMT probability theorem or fresh median repetition is claimed here.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PaidAEPrecision

open TaylorFiniteInstructions FilteredEvolution
open scoped Classical Matrix.Norms.L2Operator

def kF (h : ℕ) : ℕ := Clock.dyadicBits (512*((localQFT h).length:ℚ))

def bPhi (h : ℕ) : ℕ := Clock.dyadicBits (2048*(PaidNumericalQFT.cpCount (localQFT h):ℚ))

def bA {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) : ℕ :=
  Clock.dyadicBits (1024*((2^h-1:ℕ):ℚ)*(FiniteKnownControlWhole.rotationCount Aword:ℚ))

/-- All arithmetic is rational and finite; no positive-count premise is needed. -/
theorem access_budget_rat {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) :
    8*((2^h-1:ℕ):ℚ)*(FiniteKnownControlWhole.rotationCount Aword:ℚ)/
      (2:ℚ)^(bA h Aword)≤1/128 := by
  have hb:=Clock.dyadicBits_bound
    (1024*((2^h-1:ℕ):ℚ)*(FiniteKnownControlWhole.rotationCount Aword:ℚ))
  change _≤(2:ℚ)^(bA h Aword) at hb
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(bA h Aword))).mpr
  nlinarith

theorem phase_budget_rat (h : ℕ) :
    8*(PaidNumericalQFT.cpCount (localQFT h):ℚ)/(2:ℚ)^(bPhi h)≤1/256 := by
  have hb:=Clock.dyadicBits_bound (2048*(PaidNumericalQFT.cpCount (localQFT h):ℚ))
  change _≤(2:ℚ)^(bPhi h) at hb
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(bPhi h))).mpr
  nlinarith

theorem fourier_budget_rat (h : ℕ) :
    2*((localQFT h).length:ℚ)/(2:ℚ)^(kF h)≤1/256 := by
  have hb:=Clock.dyadicBits_bound (512*((localQFT h).length:ℚ))
  change _≤(2:ℚ)^(kF h) at hb
  apply (div_le_iff₀ (by positivity : (0:ℚ)<2^(kF h))).mpr
  nlinarith

theorem access_budget {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) :
    8*((2^h-1:ℕ):ℝ)*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/
      (2:ℝ)^(bA h Aword)≤1/128 := by
  have hh:=(Rat.cast_le (K:=ℝ)).mpr (access_budget_rat h Aword)
  push_cast at hh
  exact hh

theorem phase_budget (h : ℕ) :
    8*(PaidNumericalQFT.cpCount (localQFT h):ℝ)/(2:ℝ)^(bPhi h)≤1/256 := by
  have hh:=(Rat.cast_le (K:=ℝ)).mpr (phase_budget_rat h)
  push_cast at hh
  exact hh

theorem fourier_budget (h : ℕ) :
    2*((localQFT h).length:ℝ)/(2:ℝ)^(kF h)≤1/256 := by
  have hh:=(Rat.cast_le (K:=ℝ)).mpr (fourier_budget_rat h)
  push_cast at hh
  exact hh

theorem errorBudget_expand {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) :
    PaidAEProgram.errorBudget h Aword (kF h) (bPhi h) (bA h Aword)=
      8*((2^h-1:ℕ):ℝ)*(FiniteKnownControlWhole.rotationCount Aword:ℝ)/(2:ℝ)^(bA h Aword)+
        8*(PaidNumericalQFT.cpCount (localQFT h):ℝ)/(2:ℝ)^(bPhi h)+
          2*((localQFT h).length:ℝ)/(2:ℝ)^(kF h) := by
  simp only [PaidAEProgram.errorBudget,PaidAEProgram.controlError,PaidAEProgram.fourierError,
    PaidNumericalQFT.totalError,inv_pow]
  ring

/-- Uniformly bounded whole-program budget, with no semantic promise. -/
theorem errorBudget_le {D : ℕ} (h : ℕ) (Aword : List (Instruction D)) :
    PaidAEProgram.errorBudget h Aword (kF h) (bPhi h) (bA h Aword)≤1/64 := by
  rw [errorBudget_expand]
  linarith [access_budget h Aword,phase_budget h,fourier_budget h]

/-- The actual existing program, instantiated at these three finite precisions. -/
def instructions (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    List (Instruction (PaidAECommonFrame.physicalWidth h D)) :=
  PaidAEProgram.instructions h D Aword r (kF h) (bPhi h) (bA h Aword)

theorem resources (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((instructions h D Aword r).map interpret) ∧
      QueryCount (reflectionCompile ((instructions h D Aword r).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions h D Aword r).map interpret))≤PaidAEProgram.gateBudget h D Aword :=
  PaidAEProgram.resources h D Aword r (kF h) (bPhi h) (bA h Aword) hA

theorem inverse_resources (h D : ℕ) (Aword : List (Instruction D)) (r : Fin D)
    (hA : reflectionLegal (Aword.map interpret)) :
    reflectionLegal ((wordAdjoint (instructions h D Aword r)).map interpret) ∧
      (wordAdjoint (instructions h D Aword r)).length=(instructions h D Aword r).length ∧
      QueryCount (reflectionCompile ((wordAdjoint (instructions h D Aword r)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (instructions h D Aword r)).map interpret))≤PaidAEProgram.gateBudget h D Aword :=
  PaidAEProgram.inverse_resources h D Aword r (kF h) (bPhi h) (bA h Aword) hA

theorem kF_zero : kF 0=0 := by
  simp [kF,localQFT,localQFTRows,localQFTSwaps,localQFTSwapPrefix,Clock.dyadicBits]
theorem bPhi_zero : bPhi 0=0 := by
  simp [bPhi,PaidNumericalQFT.cpCount,localQFT,localQFTRows,localQFTSwaps,
    localQFTSwapPrefix,Clock.dyadicBits]

theorem bA_zero_counter {D : ℕ} (Aword : List (Instruction D)) : bA 0 Aword=0 := by
  simp [bA,Clock.dyadicBits]

theorem bA_zero_rotations {D : ℕ} (h : ℕ) (Aword : List (Instruction D))
    (hr : FiniteKnownControlWhole.rotationCount Aword=0) : bA h Aword=0 := by
  simp [bA,hr,Clock.dyadicBits]

theorem instructions_zero_counter (D : ℕ) (Aword : List (Instruction D)) (r : Fin D) :
    instructions 0 D Aword r=PaidAEInitializationContext.instructions 0 D Aword :=
  PaidAEProgram.instructions_zero_counter D Aword r (kF 0) (bPhi 0) (bA 0 Aword)

end QuantumAlgorithmResearch.DenseHistory.PaidAEPrecision
